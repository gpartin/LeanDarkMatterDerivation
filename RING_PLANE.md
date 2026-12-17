# Whole-plane test of the ring response

## Preflight

The [single-bond comparison](RING_RETURN.md) found a positive excess on layer 4. Check whether summing the entire plane between z = 1 and z = 2 preserves that excess for exactly the same (1, −i) and (1, 1) launches. Check layer 3 separately and the sum of both readings. Positive is toward the ring.

Use the [unchanged v40.5 equations, hashes and dependencies](FOUNDATIONS.md), the live reciprocal two-component Ψ restriction and its probe phase current. Prove the support bound on the infinite lattice and include every crossing C19 face and edge once. Keep the source component off axis even where it overlaps the probe. Use exact kernel arithmetic with no simulation, held profile, clipping, fitted terms, selected signs or discarded compensating bonds.

This is a discrete diagnostic of redistribution in the substrate probe. Even a strict excess over the standing control would leave sustained acceleration, a regional energy excess, internal calibration and a fixed-scale continuum limit open.

## What survives on the full plane

Both launches transfer probe phase charge toward the source across this plane. **The circulating launch transfers less.** In particular, on layer 4 the other 244 crossing bonds taken together more than offset the small positive difference on the axial bond. Replacing the plane by the central detector would give the wrong sign for the difference.

The signed difference below is circulating minus standing. Current uses [the existing phase-charge convention](LeanDarkMatterDerivation/Flow.lean). Figures are rounded from strict bounds in [PlaneResult](LeanDarkMatterDerivation/PlaneResult.lean).

| Reading | Circulating | Standing | Difference |
|---|---:|---:|---:|
| Layers 1 and 2, individually | 0 | 0 | 0 |
| Layer 3 | 1.51398510094 × 10⁻⁸ | 1.51398510094 × 10⁻⁸ | −3.3881 × 10⁻²⁰ |
| Layer 4 | 1.688503193582 × 10⁻⁶ | 1.688503193585 × 10⁻⁶ | −3.48585 × 10⁻¹⁸ |
| Layers 1–4 together | 1.703643044591 × 10⁻⁶ | 1.703643044595 × 10⁻⁶ | −3.51973 × 10⁻¹⁸ |

The difference uses the unrounded readings. Layer 3 already distinguishes these launches away from the axis while the two axial readings still agree. On layer 4 the central bond alone gives a positive difference between 1.63 × 10⁻²¹ and 1.64 × 10⁻²¹. The full plane gives a difference between −3.49 × 10⁻¹⁸ and −3.48 × 10⁻¹⁸. The four-layer cumulative difference lies strictly between −3.53 × 10⁻¹⁸ and −3.51 × 10⁻¹⁸.

## Why no bond is missing

1. [PlaneSupport](LeanDarkMatterDerivation/PlaneSupport.lean) proves by two-step induction that the probe amplitude vanishes when either transverse coordinate exceeds the layer number minus one in absolute value, starting on layer 1. A site with zero probe on both input layers and zero probe on all current neighbors stays at zero for the next update, even with the full live source and χ. The plane is an infinite sum. For layers 1–4 it equals the sum over the 7 by 7 square centered on the axis.
2. C19 changes z by at most one. From each lower site only directions 4, 11, 13, 15 and 17 cross upwards. These give one face of weight 2 and four edges of weight 1. Negating the outward current counts transfer toward the ring. Each bond occurs once, with its reverse excluded. This yields 245 terms including zeros. The proof checks the direction indices against C19Core.
3. [PlaneData](LeanDarkMatterDerivation/PlaneData.lean) reuses identical arguments in the spatial expressions. The identity `share_id` holds for every site, including sites outside the cache. [PlaneFields](LeanDarkMatterDerivation/PlaneFields.lean) derives the expressions from the existing reciprocal forces. The off-axis calculation retains both Ψ components, the live χ reaction and the probe backreaction.
4. [PlaneScale](LeanDarkMatterDerivation/PlaneScale.lean) converts each exact complex product to the native signed flux. [PlaneNumbers](LeanDarkMatterDerivation/PlaneNumbers.lean) checks the sums for x < 0 and x ≥ 0 separately by kernel reduction. The integers are proposed bounds only. Each bound is checked directly against the original field expressions after clearing positive denominators. The final proof adds both parts, allowing an error below 10⁻²⁵ per full reading. No floating-point cancellation decides a sign.

## Implication for V2

These are two energy-matched preparations of the same free equations. The test compares the phase patterns, including all their interference effects. Source Ψ vanishes on the axis by symmetry, but the full off-axis probe is free to overlap the source. The plane is a lattice diagnostic of a substrate current. It does not measure an isolated body's acceleration or establish a gravitational force.

This early window fails the extra inward transfer criterion for the chosen pair. A common inward response to both preparations cannot be credited to circulation. A sustained effect would have to overcome the measured shortfall, remain after accounting for all crossing bonds and direct overlap, and coexist with an energy excess on the same history. No conclusion about all later times, all configurations, or a continuum halo follows.

Run `python verify.py` from the project root. Setting `LEAN_NUM_THREADS=1` limits concurrent work when memory is tight.
