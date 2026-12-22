package io.github.ezn24.droidcar.video

import java.io.ByteArrayOutputStream

/**
 * Zero-copy H.264 CABAC slice-header rewriter for CarlinKit UC2W (Magic-Car-Link-1.00).
 *
 * Why this exists:
 * UC2W never converts AirPlay VideoConfig (avcC) to Annex-B SPS/PPS on CarLife port 8240 and actively
 * strips any in-band SPS NALs (nal_type == 7) from OP_FRAME. CarLife head units (e.g. 2018 Toyota IZOA)
 * therefore keep decoding phone frames under UC2W's own idle-screen SPS/PPS:
 *   - SPS: High L3.1, 1280x720, log2_max_frame_num_minus4 = 8 (12-bit frame_num),
 *          pic_order_cnt_type = 0, log2_max_pic_order_cnt_lsb_minus4 = 9 (13-bit poc_lsb),
 *          max_num_ref_frames = 4, frame_mbs_only = 1
 *   - PPS: CABAC (entropy_coding_mode_flag = 1), pic_init_qp_minus26 = 0,
 *          deblocking_filter_control_present_flag = 1
 *
 * Real iPhones happen to emit those exact SPS/PPS syntax parameters, whereas Android hardware encoders
 * (e.g. Qualcomm c2.qti.avc.encoder) emit log2_max_frame_num_minus4 = 0 (4-bit frame_num),
 * pic_order_cnt_type = 2 (0-bit poc_lsb), and pic_init_qp_minus26 = -6.
 *
 * Because CABAC slice_data() starts on a byte boundary after cabac_alignment_one_bit, we rewrite only
 * the ~6-10 byte slice header to match UC2W's idle SPS/PPS and copy the entire CABAC payload verbatim.
 */
internal class MagicCarLinkSliceRewriter private constructor(
    val srcLog2MaxFrameNumMinus4: Int,
    val srcPicOrderCntType: Int,
    val srcLog2MaxPicOrderCntLsbMinus4: Int,
    val srcPicInitQpMinus26: Int,
    val srcDeblockingFilterControl: Boolean,
) {
    private var lastRefFrameNum = 0

    fun summary(): String =
        "src(log2_mfn_m4=$srcLog2MaxFrameNumMinus4, poc_type=$srcPicOrderCntType, " +
            "qp_m26=$srcPicInitQpMinus26, dbf=$srcDeblockingFilterControl) -> " +
            "UC2W-idle(12b fn, 13b poc, qp_m26=0, dbf=true)"

    /**
     * Rewrites a single length-prefixed H.264 payload ([4B BE len][NAL]) in place if it is a single
     * IDR (type 5) or non-IDR (type 1) CABAC slice. Returns the original array unchanged if unsupported.
     */
    fun rewriteLengthPrefixed(plain: ByteArray): ByteArray {
        if (plain.size < 6) return plain
        val nalLen =
            ((plain[0].toInt() and 0xFF) shl 24) or
                ((plain[1].toInt() and 0xFF) shl 16) or
                ((plain[2].toInt() and 0xFF) shl 8) or
                (plain[3].toInt() and 0xFF)
        if (nalLen + 4 != plain.size) return plain
        val nalHdr = plain[4].toInt() and 0xFF
        val nalType = nalHdr and 0x1F
        if (nalType != 1 && nalType != 5) return plain
        return runCatching {
            val rewrittenNal = rewriteNal(plain, 4, nalLen)
            val out = ByteArray(4 + rewrittenNal.size)
            out[0] = ((rewrittenNal.size ushr 24) and 0xFF).toByte()
            out[1] = ((rewrittenNal.size ushr 16) and 0xFF).toByte()
            out[2] = ((rewrittenNal.size ushr 8) and 0xFF).toByte()
            out[3] = (rewrittenNal.size and 0xFF).toByte()
            System.arraycopy(rewrittenNal, 0, out, 4, rewrittenNal.size)
            out
        }.getOrElse { plain }
    }

    private fun rewriteNal(
        buf: ByteArray,
        nalStart: Int,
        nalLen: Int,
    ): ByteArray {
        val nalHdr = buf[nalStart].toInt() and 0xFF
        val nalRefIdc = (nalHdr ushr 5) and 0x03
        val nalType = nalHdr and 0x1F
        val bodyStart = nalStart + 1
        val bodyLen = nalLen - 1

        // Unescape only the slice-header prefix (max 32 RBSP bytes is plenty for any H.264 slice header).
        val (rbspPrefix, rbspToEbsp) = unescapePrefix(buf, bodyStart, bodyLen, 32)
        val br = BitReader(rbspPrefix)
        val bw = BitWriter()

        val firstMb = br.ue()
        val sliceType = br.ue()
        br.ue() // src pps_id
        br.u(srcLog2MaxFrameNumMinus4 + 4) // src frame_num

        val outFrameNum: Int
        if (nalType == 5) {
            lastRefFrameNum = 0
            outFrameNum = 0
        } else if (nalRefIdc != 0) {
            lastRefFrameNum = (lastRefFrameNum + 1) and 0xFFF
            outFrameNum = lastRefFrameNum
        } else {
            outFrameNum = (lastRefFrameNum + 1) and 0xFFF
        }

        bw.ue(firstMb)
        bw.ue(sliceType)
        bw.ue(0) // target pps_id = 0
        bw.u(outFrameNum, TARGET_FRAME_NUM_BITS)

        if (nalType == 5) {
            bw.ue(br.ue()) // idr_pic_id
        }

        if (srcPicOrderCntType == 0) {
            br.u(srcLog2MaxPicOrderCntLsbMinus4 + 4)
        }
        val pocLsb = (outFrameNum * 2) and 0x1FFF
        bw.u(pocLsb, TARGET_POC_LSB_BITS)

        val st = sliceType % 5
        if (st == 0 || st == 1) {
            val override = br.u(1)
            bw.u(override, 1)
            if (override == 1) {
                bw.ue(br.ue()) // num_ref_idx_l0_active_minus1
                if (st == 1) {
                    bw.ue(br.ue()) // num_ref_idx_l1_active_minus1
                }
            }
            // ref_pic_list_modification (L0)
            val modL0 = br.u(1)
            bw.u(modL0, 1)
            if (modL0 == 1) {
                while (true) {
                    val op = br.ue()
                    bw.ue(op)
                    if (op == 3) break
                    bw.ue(br.ue())
                }
            }
            if (st == 1) {
                val modL1 = br.u(1)
                bw.u(modL1, 1)
                if (modL1 == 1) {
                    while (true) {
                        val op = br.ue()
                        bw.ue(op)
                        if (op == 3) break
                        bw.ue(br.ue())
                    }
                }
            }
        }

        if (nalRefIdc != 0) {
            if (nalType == 5) {
                bw.u(br.u(1), 1) // no_output_of_prior_pics_flag
                bw.u(br.u(1), 1) // long_term_reference_flag
            } else {
                val adapt = br.u(1)
                bw.u(adapt, 1)
                if (adapt == 1) {
                    while (true) {
                        val op = br.ue()
                        bw.ue(op)
                        if (op == 0) break
                        if (op == 1 || op == 2 || op == 3 || op == 4 || op == 6) {
                            bw.ue(br.ue())
                        }
                        if (op == 3) {
                            bw.ue(br.ue())
                        }
                    }
                }
            }
        }

        if (st != 2) {
            bw.ue(br.ue()) // cabac_init_idc
        }

        val srcQpDelta = br.se()
        // Target PPS has pic_init_qp_minus26 = 0, so shift delta by srcPicInitQpMinus26.
        bw.se(srcQpDelta + srcPicInitQpMinus26)

        if (srcDeblockingFilterControl) {
            val dbf = br.ue()
            bw.ue(dbf)
            if (dbf != 1) {
                bw.se(br.se()) // slice_alpha_c0_offset_div2
                bw.se(br.se()) // slice_beta_offset_div2
            }
        } else {
            // Target PPS has deblocking_filter_control_present_flag = 1 -> emit default (idc=0, alpha=0, beta=0).
            bw.ue(0)
            bw.se(0)
            bw.se(0)
        }

        // CABAC alignment: advance input and pad output with 1-bits to byte boundary.
        while ((br.bitPos and 7) != 0) {
            br.u(1)
        }
        bw.alignOnes()

        val rbspTailByte = br.bitPos ushr 3
        val ebspTailOffset = rbspToEbsp[rbspTailByte]
        val remainingLen = bodyLen - ebspTailOffset

        val newHdrRbsp = bw.toByteArray()
        val out = ByteArrayOutputStream(1 + newHdrRbsp.size + 4 + remainingLen)
        out.write(nalHdr)
        var zeros = 0
        for (b in newHdrRbsp) {
            val v = b.toInt() and 0xFF
            if (zeros == 2 && v <= 3) {
                out.write(0x03)
                zeros = 0
            }
            out.write(v)
            zeros = if (v == 0) zeros + 1 else 0
        }
        // Guard the 2-byte seam between new header and copied EBSP body against creating 00 00 [00..03].
        var copyStart = bodyStart + ebspTailOffset
        var copyLen = remainingLen
        while (zeros > 0 && copyLen > 0) {
            val v = buf[copyStart].toInt() and 0xFF
            if (zeros == 2 && v <= 3) {
                out.write(0x03)
                zeros = 0
            }
            out.write(v)
            zeros = if (v == 0) zeros + 1 else 0
            copyStart++
            copyLen--
        }
        if (copyLen > 0) {
            out.write(buf, copyStart, copyLen)
        }
        return out.toByteArray()
    }

    private class BitReader(private val data: ByteArray) {
        var bitPos = 0

        fun u(n: Int): Int {
            var v = 0
            repeat(n) {
                val b = (data[bitPos ushr 3].toInt() ushr (7 - (bitPos and 7))) and 1
                v = (v shl 1) or b
                bitPos++
            }
            return v
        }

        fun ue(): Int {
            var zeros = 0
            while (u(1) == 0) zeros++
            return ((1 shl zeros) - 1) + if (zeros > 0) u(zeros) else 0
        }

        fun se(): Int {
            val v = ue()
            return if ((v and 1) != 0) (v + 1) ushr 1 else -(v ushr 1)
        }
    }

    private class BitWriter {
        private val buf = ByteArrayOutputStream(16)
        private var cur = 0
        private var nbits = 0

        fun u(value: Int, n: Int) {
            for (i in n - 1 downTo 0) {
                cur = (cur shl 1) or ((value ushr i) and 1)
                nbits++
                if (nbits == 8) {
                    buf.write(cur)
                    cur = 0
                    nbits = 0
                }
            }
        }

        fun ue(value: Int) {
            val v = value + 1
            val bits = 32 - Integer.numberOfLeadingZeros(v)
            u(0, bits - 1)
            u(v, bits)
        }

        fun se(value: Int) {
            val mapped = if (value > 0) value * 2 - 1 else -value * 2
            ue(mapped)
        }

        fun alignOnes() {
            while (nbits != 0) u(1, 1)
        }

        fun toByteArray(): ByteArray = buf.toByteArray()
    }

    companion object {
        private const val TARGET_FRAME_NUM_BITS = 12 // log2_max_frame_num_minus4 = 8
        private const val TARGET_POC_LSB_BITS = 13 // log2_max_pic_order_cnt_lsb_minus4 = 9

        /** Real iPhone AirPlay/210.81 1280x720 High L3.1 VideoConfig body matching UC2W idle SPS/PPS syntax. */
        val IPHONE_1280X720_AVCC_BODY: ByteArray =
            byteArrayOf(
                0x01, 0x64, 0x00, 0x1F, 0xFF.toByte(), 0xE1.toByte(), 0x00, 0x14,
                0x27, 0x64, 0x00, 0x1F, 0xAC.toByte(), 0x13, 0x14, 0x50,
                0x14, 0x01, 0x6E, 0x9B.toByte(), 0x80.toByte(), 0x86.toByte(), 0x83.toByte(), 0x03,
                0x68, 0x22, 0x11, 0x96.toByte(),
                0x01, 0x00, 0x04,
                0x28, 0xEE.toByte(), 0x3C, 0xB0.toByte(),
                0x02, 0x00, 0x00, 0x00,
            )

        private fun unescapePrefix(
            buf: ByteArray,
            start: Int,
            len: Int,
            maxRbsp: Int,
        ): Pair<ByteArray, IntArray> {
            val rbsp = ByteArray(maxRbsp)
            val map = IntArray(maxRbsp + 1)
            var outIdx = 0
            var i = 0
            var zeros = 0
            while (i < len && outIdx < maxRbsp) {
                val b = buf[start + i].toInt() and 0xFF
                if (zeros == 2 && b == 3) {
                    zeros = 0
                    i++
                    continue
                }
                rbsp[outIdx] = b.toByte()
                map[outIdx] = i
                outIdx++
                zeros = if (b == 0) zeros + 1 else 0
                i++
            }
            map[outIdx] = i
            return rbsp.copyOf(outIdx) to map
        }

        private fun unescapeAll(nal: ByteArray): ByteArray {
            val out = ByteArrayOutputStream(nal.size)
            var zeros = 0
            for (i in 1 until nal.size) {
                val b = nal[i].toInt() and 0xFF
                if (zeros == 2 && b == 3) {
                    zeros = 0
                    continue
                }
                out.write(b)
                zeros = if (b == 0) zeros + 1 else 0
            }
            return out.toByteArray()
        }

        /**
         * Builds a rewriter from the encoder's raw SPS and PPS NALs (without Annex-B start codes).
         * Returns null if the encoder is not CABAC High/Main or uses unsupported SPS/PPS features.
         */
        fun fromSpsPps(
            sps: ByteArray,
            pps: ByteArray,
        ): MagicCarLinkSliceRewriter? =
            runCatching {
                val spsRbsp = unescapeAll(sps)
                val sr = BitReader(spsRbsp)
                val profileIdc = sr.u(8)
                sr.u(8) // constraint flags
                sr.u(8) // level_idc
                sr.ue() // sps_id
                if (profileIdc in setOf(100, 110, 122, 244, 44, 83, 86, 118, 128, 138, 139, 134, 135)) {
                    val chroma = sr.ue()
                    if (chroma == 3) sr.u(1)
                    sr.ue() // bit_depth_luma_minus8
                    sr.ue() // bit_depth_chroma_minus8
                    sr.u(1) // qpprime_y_zero_transform_bypass_flag
                    val scaling = sr.u(1)
                    if (scaling == 1) {
                        val count = if (chroma != 3) 8 else 12
                        repeat(count) { idx ->
                            if (sr.u(1) == 1) {
                                val size = if (idx < 6) 16 else 64
                                var lastScale = 8
                                var nextScale = 8
                                repeat(size) {
                                    if (nextScale != 0) {
                                        nextScale = (lastScale + sr.se() + 256) % 256
                                    }
                                    if (nextScale != 0) lastScale = nextScale
                                }
                            }
                        }
                    }
                }
                val log2MfnM4 = sr.ue()
                val pocType = sr.ue()
                val log2PocM4 =
                    when (pocType) {
                        0 -> sr.ue()
                        2 -> 0
                        else -> return null
                    }

                val ppsRbsp = unescapeAll(pps)
                val pr = BitReader(ppsRbsp)
                pr.ue() // pps_id
                pr.ue() // sps_id
                val entropyCoding = pr.u(1)
                if (entropyCoding != 1) return null // requires CABAC for byte-aligned slice_data
                val bottomFieldPicOrder = pr.u(1)
                if (bottomFieldPicOrder != 0) return null
                val numSliceGroupsM1 = pr.ue()
                if (numSliceGroupsM1 != 0) return null
                pr.ue() // num_ref_idx_l0_default_active_minus1
                pr.ue() // num_ref_idx_l1_default_active_minus1
                val weightedPred = pr.u(1)
                val weightedBipred = pr.u(2)
                if (weightedPred != 0 || weightedBipred != 0) return null
                val picInitQpM26 = pr.se()
                pr.se() // pic_init_qs_minus26
                pr.se() // chroma_qp_index_offset
                val dbfControl = pr.u(1) == 1

                MagicCarLinkSliceRewriter(
                    srcLog2MaxFrameNumMinus4 = log2MfnM4,
                    srcPicOrderCntType = pocType,
                    srcLog2MaxPicOrderCntLsbMinus4 = log2PocM4,
                    srcPicInitQpMinus26 = picInitQpM26,
                    srcDeblockingFilterControl = dbfControl,
                )
            }.getOrNull()
    }
}
