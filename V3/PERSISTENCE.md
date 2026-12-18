# Dark Matter V3 · How far the inward signal travels

**The first two arrivals carry an inward signal at every finite diagonal distance. The leading energy has zero limiting sideways slope.** Both statements hold for the same pair of freely evolving histories in [DentOptics.paired](DentHeading.lean). These describe different measurements. Neither determines the angle of the main pulse.

Start with the [matched crossing](README.md) and its equation lock and SHA-256 values. This result extends V405-DM-LENSING-CROSSING-20261218. Prior comparisons include V405-LENSING-WEAK_ONSET-20261217, V405-LENSING-GLOBAL-20261217 and V405-LENSING-TRAILING-20261218. Reproduce with `python -X utf8 V3/verify.py` from the Dark Matter root using the [pinned sibling checkouts](REUSE.md).

## What would count as persistence?

The target is an inward outgoing direction in excess of the matched comparison. A signed reading during contact leaves open a subsequent cancellation. Test the sign separately from the displacement of energy with propagation distance. Require the same two histories throughout, a forward link, both sides of the aperture, and a reference whose sideways signal is independently calculated. A claim about the complete outgoing pulse also needs control of later arrivals and exchange between modes.

Both histories evolve complex Ψ and χ by the unchanged v40.5 centered update. There are no simulations, held lenses, new forces, projections during evolution or repeated preparations. Only the diagnostic selects planes. The initial material match holds through layer 3 with equal Ψ-dependent forward energy on layers 2–3. It is not an all-time matter or equal total energy constraint. The compensated reference starts with a different axial χ velocity. The initial strip agrees with prepared Maxwell samples under the conditions in the crossing proof.

## Two successive readings

Use depth y+z and count advances n from contact. The strip starts at depth zero, centered on x = 1. Positive transverse response points toward smaller x. The measured plane has depth 2n and uses layers n+2 and n+3. The projection includes the in-plane links from a sufficiently wide aperture on both sides. It omits cross-plane links. A separate positive forward bracket checks the outgoing diagonal link at the translated origin.

1. [DentFront](DentFront.lean) imports the lensing plane geometry. A C19 step can gain two depth units only along one diagonal. At the first arrival Ψ vanishes on the plane, and the deviation of χ from (0,0,19) is the original profile scaled by tₙ = (2/361)ⁿ. Both histories give identical first transverse samples. Their axial difference travels with the front.
2. [DentLag](DentLag.lean) and [DentEcho](DentEcho.lean) propagate the next transverse difference. The C19 spring carries forward the preceding difference. The local well adds a signed increment. Only the ray from O differs in this second sample on the plane.
3. [DentGain](DentGain.lean) and [DentDecay](DentDecay.lean) establish the sign and convergence by the odd fifth power and a summable geometric bound. [DentPlane](DentPlane.lean) converts the difference to the lensing projection. [DentSymmetry](DentSymmetry.lean) and [DentControl](DentControl.lean) prove that the comparison gives zero by reflection about x = 1.
4. [DentDirection](DentDirection.lean) combines the initial comparison and the entire sequence. For the unit-amplitude example at sufficiently small positive wave numbers, every finite reading is inward. Its magnitude tends to zero. After division by the squared first-arrival amplitude it tends to a strictly positive finite constant. Amplitude 2 reverses the sign at every distance.

For amplitude a, axial drop d = 409/6859 and reference drop b = 19 − √(361 − a²), the exact projection difference is

```text
R(x,u) = −3 [x² + (19 − u)² − 361]⁵ / 19⁸
Mₙ = Σ(k=0..n) [R(tₖ a,tₖ d) − R(tₖ a,tₖ b)] / 361
ΔKₙ = (tₙ a)² Mₙ
```

The normalized value is a ratio of field observables. The axial disturbance itself also reaches the detector. Following this signal does not isolate light after separation from χ.

## Does the front keep a deflection angle?

[DentCone](DentCone.lean) proves a support bound for the imported nonnegative carrier energy on layers n+2 and n+3. Every site with nonzero such energy satisfies

```text
y + z + |1 − x| ≤ 2n + 5.
```

The constant includes the prepared extent, the extra layer and the energy's neighbor links. [DentHeading](DentHeading.lean) takes any finite aperture at depth at least 2n − l. For 0 ≤ l ≤ n and n positive, the ratio of signed transverse to longitudinal energy moments obeys

```text
|Σ (1 − x) E / Σ (y + z) E| ≤ (l + 5) / n.
```

A window with zero denominator has value zero by convention and supplies no detected angle. For every sequence of apertures with l/n tending to zero, each slope tends to zero, as does their difference. This includes fixed and sublinearly growing windows. The bound is geometric and applies even if the front contains very little of the total energy. It does not bound the slope of the slower bulk.

## Reuse and remaining question

The lensing provider owns `Flyby.atDepth`, `Carrier.energy`, its positivity, the momentum projection and the free update. V3 owns the compact preparation, its support bound and the matched comparison. The provider's populated rotating background in [TailPersistence](../../LeanLensingDerivation/LightDeflection/TailPersistence.lean) differs from this preparation. Importing its conclusion would require proving its premises here. The [audit](AuditV3.lean) checks the imported interface and the compiled V3 declarations.

For the next test, separate the later outgoing energy using a depth lag proportional to travel time. Control the signed return, exchange and remaining matter on those same two histories. A nonzero angular surplus requires a comparison of the main outgoing signals after separation. Report the fraction of energy captured. An empty or fading leading aperture cannot stand in for the full pulse.

All slopes above use external lattice coordinates. An inhabitant would need direction measurements from separated substrate detectors, a matter calibration and a fixed-scale continuum comparison. A lasting lensing surplus or halo remains open. **REPRESENTATION AUDIT INCOMPLETE** for a physical angle.
