package io.github.ezn24.droidcar.input

import org.junit.Assert.assertArrayEquals
import org.junit.Assert.assertEquals
import org.junit.Assert.assertNull
import org.junit.Test

class TouchRangeTest {
    private fun bytes(vararg v: Int) = ByteArray(v.size) { v[it].toByte() }

    /** Digitizer, one finger: tip switch, then X and Y each with their own 16-bit logical maximum. */
    private fun descriptor(
        maxX: Int,
        maxY: Int,
    ) = bytes(
        0x05,
        0x0D,
        0x09,
        0x04,
        0xA1,
        0x01,
        0x09,
        0x22,
        0xA1,
        0x02,
        0x09,
        0x42,
        0x15,
        0x00,
        0x25,
        0x01,
        0x75,
        0x01,
        0x95,
        0x01,
        0x81,
        0x02,
        0x75,
        0x07,
        0x95,
        0x01,
        0x81,
        0x03,
        0x05,
        0x01,
        0x09,
        0x30,
        0x15,
        0x00,
        0x26,
        maxX and 0xFF,
        maxX shr 8,
        0x75,
        0x10,
        0x95,
        0x01,
        0x81,
        0x02,
        0x09,
        0x31,
        0x26,
        maxY and 0xFF,
        maxY shr 8,
        0x81,
        0x02,
        0xC0,
        0xC0,
    )

    @Test
    fun readsXAndYMaximaFromTheDescriptor() {
        assertArrayEquals(intArrayOf(3792, 1108), TouchReports.logicalRange(descriptor(3792, 1108)))
    }

    @Test
    fun noGenericDesktopAxesGiveNoRange() {
        assertNull(TouchReports.logicalRange(bytes(0x05, 0x0C, 0x09, 0x01, 0xA1, 0x01, 0x25, 0x01, 0x81, 0x02, 0xC0)))
    }

    @Test
    fun aDoubledRangeIsScaledToTheView() {
        val c = TouchReports.Contact(0, 3600, 973, true)
        val v = TouchReports.toView(c, intArrayOf(3792, 1108), 1896, 554)
        assertEquals(1800, v.xPixels)
        assertEquals(486, v.yPixels)
    }

    @Test
    fun aPixelRangeIsLeftAsItIs() {
        val c = TouchReports.Contact(0, 1100, 500, true)
        assertEquals(c, TouchReports.toView(c, intArrayOf(1160, 540), 1160, 540))
    }

    @Test
    fun aNominalHugeRangeIsLeftAsItIs() {
        val c = TouchReports.Contact(0, 1100, 500, true)
        assertEquals(c, TouchReports.toView(c, intArrayOf(32767, 32767), 1160, 540))
    }

    @Test
    fun normalized32767RangeScalesWhenEnabled() {
        val c = TouchReports.Contact(0, 16384, 16384, true)
        val v = TouchReports.toView(c, intArrayOf(32767, 32767), 1280, 720, scaleLargeRange = true)
        assertEquals(640, v.xPixels)
        assertEquals(360, v.yPixels)
    }
}
