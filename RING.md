# Ring current and isolated probe

## Preflight

Aim for a localized, current-bearing dent that gives an inward excess over a matched source. Use the [locked action and pins](FOUNDATIONS.md), [V2 criteria](V2_STAGES.md) and the existing two-component Ψ restriction with full reciprocal χ backreaction. Work by symbolic identities and induction, without simulation, holding χ, projecting the fields, adding forces or dropping unfavorable readings.

* Native checks. A finite C19 loop should carry a signed current around every turn. Compare both circulations, two real standing patterns and a probe alone. Check every launch energy allocation, χ response, finite propagation and signed compensation.
* Detector checks. Prepare two substrate samples above the center, on the axis. Require source Ψ to vanish there by symmetry of the free evolution, even after the front reaches the axis. Compare the signed probe transfer between the samples. Distinguish identical clock or transfer readings from identical fields off axis. A signal on one bond does not determine total motion or mass.
* V2 checks. Require a sustained excess over the matter control, a signed finite-region estimate exceeding the native energy on the same history, and independent inward motion. A short response or a freely chosen initial phase is insufficient. Lattice distances and indices are diagnostics. Physical gravity would require a calibrated material readout and a fixed-scale continuum limit.

## What the test decided

[ring_test](LeanDarkMatterDerivation/RingResult.lean) in the `Dent.Ring` namespace brings the comparisons onto the same free history. The ring creates a dent. The detector stays clear of source Ψ. The first measured transfer on the central bond is outward and the same as in an energy-matched standing pattern. The 19-site inference at dent onset lies below the native energy increment. These are negative results for this preparation and these readings. The [next reading](RING_RETURN.md) reverses sign in both cases. The circulating case has a small positive excess over the (1, 1) standing control.

### Launch and controls

Use the existing [two components of Ψ and live χ](LeanDarkMatterDerivation/Duo.lean), checked by unrestricted variations against the pinned action. Positions and layer numbers are lattice diagnostics. There is no time stepping by simulation. [RingSource](LeanDarkMatterDerivation/RingSource.lean) supplies two layers of initial data with χ = 19 on both. The carrier starts at zero on layer 0. The probe has amplitudes −i and 1 on the two layers at (0,0,1) and (0,0,2). All other probe sites start at zero.

On layer 1 the source occupies the four axial neighbors of the origin in the xy plane. Consecutive sites are **edge neighbors of weight one**. All C19 bonds, including those outside this loop, remain active. The four nonzero source amplitudes at east, north, west and south are a, b, −a, −b. The phase winding is prepared.

| Test | a | b | Role |
|---|---|---|---|
| Circulating | 1 | −i | Positive launch current around all four edges |
| Reversed | 1 | i | Check sensitivity to reversal |
| Standing | 1 | 1 or −1 | Same density and launch energy, zero loop current |
| Reference | 0 | 0 | Subtract the probe's own effects |

All unit choices have the same initial energy at every site. The increment relative to the reference is 361/2 per occupied site. [RingLoop](LeanDarkMatterDerivation/RingLoop.lean) proves equal positive current around all four turns on layers 1 and 2 in the circulating case. This is signed phase transport. It does not identify a rotating galaxy or an orbiting bound object.

### What changed when the current turned

[RingStencil](LeanDarkMatterDerivation/RingStencil.lean) checks the integer stencil on spatial masks against the native C19 operator. [RingMasks](LeanDarkMatterDerivation/RingMasks.lean) and [RingResponse](LeanDarkMatterDerivation/RingResponse.lean) derive the first live response analytically. At a ring site the two other occupied neighbors contribute opposite amplitudes. The χ level drops to 19 − 409/6859 for all unit phases.

At the off-axis corner (1,1,0), the transmitted carrier amplitude is 4(a+b)/361. Its squared magnitude takes the values 0 and 64/361² for the two real patterns and 32/361² for the circulating pattern. The direction change therefore matters away from the axis. This site contains arriving source Ψ and cannot isolate a gravitational signal.

[RingAxis](LeanDarkMatterDerivation/RingAxis.lean) proves that turning the native state by 180 degrees changes the sign of the carrier while preserving the probe and χ. The free update preserves this symmetry, so the carrier amplitude vanishes on the complete z axis forever. The spring is live and the probe can spread. [RingMirror](LeanDarkMatterDerivation/RingMirror.lean) proves that reversing the circulation preserves axial transfer **at every layer**. This compares the two winding directions. It does not establish equality with a standing wave forever.

[RingArea](LeanDarkMatterDerivation/RingArea.lean) and [RingMeter](LeanDarkMatterDerivation/RingMeter.lean) give the exact reciprocal response at both receivers. The signed probe phase current is positive toward the ring. It is zero on layers 1 and 2. On layer 3 the probe alone gives zero. All unit-phase source patterns give the same strictly negative reading. This tests a single bond between material samples. Total probe displacement and gravitational acceleration would require further measurements.

### Energy and compensation

[RingClock](LeanDarkMatterDerivation/RingClock.lean) reuses the signed V1 decoder and the V2 boundary weights on the origin and all 18 neighbors. Relative to the probe-only history, the layer-2 estimate is 80 × D × 409/(6859 × χref), strictly between 101 and 102. D and χref come from the gravity library. [RingBudget](LeanDarkMatterDerivation/RingBudget.lean) bounds the energy increment on the same sites using the native two-layer convention (1,2). The local potential alone contributes at least 722. The kinetic and directed bond differences are nonnegative. The estimate therefore undercounts this source. The gravity library's weak, decaying-source calibration on its populated background does not automatically apply to this vacuum launch. This is a test of the estimator in lattice units.

[RingExterior](LeanDarkMatterDerivation/RingExterior.lean) retains all compensating sites. At every finite layer n the differential signed estimate sums to zero in the centered box of radius n+3. The radius increases with n. No conclusion follows about a smaller region, a late-time limit at fixed radius, or an orbital force.

### Where to resume

The [return proof](RING_RETURN.md) establishes a difference on layer 4. The [whole-plane proof](RING_PLANE.md) shows that the other bonds more than cancel the central excess. Test a regional energy comparison on the same history before interpreting a probe current gravitationally. The layer-3 axial reading is the same for all unit phases. The whole-plane reading can distinguish them. Use [the V2 plan](V2_STAGES.md) to track the remaining common-history requirements. Run `python verify.py` from this repository to reproduce the build and compiled-declaration audit.
