package io.github.ezn24.droidcar.video

import org.junit.Assert.assertEquals
import org.junit.Assert.assertFalse
import org.junit.Assert.assertTrue
import org.junit.Test

/** Re-prime ordering for adapter re-entry: config + IDR, and nothing of the old GOP after them. */
class RePrimeGateTest {
    @Test
    fun onlyVw4211AvcOptsIntoTheExtraConfig() {
        assertTrue(RePrimeGate.needsVwConfig("VW4211", false))
        assertTrue(RePrimeGate.needsVwConfig(" vw4211_ ", false))
        assertFalse(RePrimeGate.needsVwConfig("VW4211_", true))
        assertFalse(RePrimeGate.needsVwConfig("VW4211__", false))
        assertTrue(RePrimeGate.needsVwConfig("vw4211", false))
        assertFalse(RePrimeGate.needsVwConfig("VW4211", true))
        assertFalse(RePrimeGate.needsVwConfig("VW42110", false))
        assertFalse(RePrimeGate.needsVwConfig("VW4131", false))
        assertFalse(RePrimeGate.needsVwConfig(null, false))
    }

    @Test
    fun framesPassUntouchedWithoutARequest() {
        val gate = RePrimeGate()
        assertEquals(RePrimeGate.Decision.SEND, gate.onFrame(keyFrame = false, nowMillis = 0))
        assertEquals(RePrimeGate.Decision.SEND, gate.onFrame(keyFrame = true, nowMillis = 1))
    }

    @Test
    fun oldGopFramesAreHeldBackUntilTheIdr() {
        val gate = RePrimeGate()
        gate.request(1_000)
        assertTrue(gate.pending)
        assertEquals(RePrimeGate.Decision.DROP, gate.onFrame(keyFrame = false, nowMillis = 1_033))
        assertEquals(RePrimeGate.Decision.DROP, gate.onFrame(keyFrame = false, nowMillis = 1_066))
        assertEquals(RePrimeGate.Decision.SEND_WITH_CONFIG, gate.onFrame(keyFrame = true, nowMillis = 1_100))
        assertFalse(gate.pending)
        // The frames after the IDR reference it: sent normally.
        assertEquals(RePrimeGate.Decision.SEND, gate.onFrame(keyFrame = false, nowMillis = 1_133))
    }

    @Test
    fun aLostRequestStopsHoldingBackAfterTheWindow() {
        val gate = RePrimeGate(maxWaitMillis = 500)
        gate.request(0)
        assertEquals(RePrimeGate.Decision.DROP, gate.onFrame(keyFrame = false, nowMillis = 499))
        assertEquals(RePrimeGate.Decision.SEND_WITH_CONFIG_TIMEOUT, gate.onFrame(keyFrame = false, nowMillis = 500))
        assertFalse(gate.pending)
    }

    @Test
    fun repeatedRequestsKeepTheFirstDeadline() {
        val gate = RePrimeGate(maxWaitMillis = 500)
        gate.request(0)
        gate.request(400)
        assertEquals(RePrimeGate.Decision.SEND_WITH_CONFIG_TIMEOUT, gate.onFrame(keyFrame = false, nowMillis = 500))
    }

    @Test
    fun magicCarLinkForceKeyFrameCooldownThrottlesPeriodicStorm() {
        assertTrue(VideoSender.shouldForwardMagicKeyFrame(nowMs = 1_000L, lastRequestMs = 0L))
        assertFalse(VideoSender.shouldForwardMagicKeyFrame(nowMs = 2_200L, lastRequestMs = 1_000L))
        assertFalse(VideoSender.shouldForwardMagicKeyFrame(nowMs = 5_999L, lastRequestMs = 1_000L))
        assertTrue(VideoSender.shouldForwardMagicKeyFrame(nowMs = 6_000L, lastRequestMs = 1_000L))
    }
}
