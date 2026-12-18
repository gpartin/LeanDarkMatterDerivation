# Dark Matter V3 · A matched optical crossing

**An inward impulse survives the full C19 sum in a finite example. Its sign depends on the probe.** We prepared two freely evolving histories with equal material fields through layer 3 and equal material energy at every site over the measured interval. The same incident transverse signal picks up inward momentum in the history with a residual axial χ depression. In the matched reference the sideways momentum stays zero. A stronger probe reverses the difference.

Read [the witness](DentResult.lean), [the sign test](DentSign.lean), [the reuse map](REUSE.md) and [the V2 measurement boundary](../DYNAMIC_INFERENCE.md).

## Regional inference

[The layer 37 comparison](SURPLUS.md) passes on the central preparation. The static estimate exceeds the full regional energy in a weak launch interval. It has the opposite sign on the two preceding layers. The three probe trials concern first contact, independently of the static inference.

## Later probes

The [first delay example](DELAYS.md) has a deeper rim. In the [central depression example](CENTER.md), the axial field starts flat and the material preparation changes. All three contact readings and all three final increments point inward on arrival layers 35–37. The local axial term exceeds the magnitude of the direct material term. Each probe travels on a separate free history. The sign concerns the leading edge.

## What was tested

The target for this proof is a **finite difference in the transverse carrier momentum at matched Ψ**. Require a positive forward input, zero initial sideways projection, every contributing bond, reciprocal evolution and an independent material-energy comparison. Reject a sign prescribed at the detector, summing only the inner side, resetting the fields, dropping the spring or treating zero instantaneous Ψ as zero material energy. The only live mechanism is the v40.5 centered advance from two prepared layers. All comparisons below are algebraic. There are no trajectory simulations.

Three earlier results motivate this check. V405-LENSING-GLOBAL-20261217 supplies an antisymmetric momentum sum. V405-LENSING-WEAK_ONSET-20261217 already showed an early inward signal on a populated point-source background. V405-LENSING-TRAILING-20261218 distinguishes an early shift from sustained direction. Here the question changes to the effect of a localized axial dent while the material contribution is matched. The earlier populated-background and late-time hypotheses do not transfer automatically.

## Preparation and control

Coordinates in this diagnostic are lattice coordinates. The chosen incident direction is (0,1,1). The transverse coordinate increases toward smaller x, so a positive transverse impulse points toward the origin O from the incident axis x = 1. The forward projection uses y + z. The two coordinate axes have different lengths. Their projection values are not physical angles.

1. Use the V2 material crest at O on layer 1. A rear sample of the incident Maxwell carrier sits at (1,−1,−1), outside O's C19 neighborhood. At contact on layer 2 the transverse sample spans O, (1,0,0) and (2,0,0). [DentProbe](DentProbe.lean) verifies the sampled values against successive layers of a native Maxwell plane wave in a common phase frame. The matched control has the full carrier triple on that aperture. In the dented case the transverse component agrees, with a different axial component at O. This is compact preparation. It does not prove long-distance propagation of a pure Maxwell mode.
2. [DentBridge](DentBridge.lean) uses exact reversal to prepare the shared earlier data from the incident sample and a reference aperture. The only initial difference is χ component 2 at O on layer 0. In the test it equals 19 on both layers 0 and 1. The reference changes its initial value to compensate the subsequent drop and reach the unperturbed carrier bias. This changes initial substrate motion and can change total energy. The fields run freely after preparation. No term in the evolution knows the requested momentum.
3. The central axial value at contact in the test is c = 19 − 409/6859. Lean obtains that value by evaluating the native force at the crest with the earlier axial value 19. It equals the [V2 value](../LeanDarkMatterDerivation/DynamicPulse.lean). The reference has c = b, where b² + a² = 361 and a is the transverse amplitude. The states share the same transverse data on layers 1 and 2. The radial drop concerns the axial component. The full χ norm also includes the probe.
4. Both material amplitudes vanish at contact. The previous material sample still matters. At layer 3 the material field is the negative of the crest. [DentSignal](DentSignal.lean) takes the difference between native forward site energy and the same energy evaluated with the two Ψ samples zeroed **only in the diagnostic**. This counts every Ψ-dependent term, including any mixed terms. It gives 361/2 at O and zero elsewhere for both histories. This example includes an instantaneous zero crossing of Ψ, with kinetic energy still present. It does not establish that the source has permanently departed.

## Why the signal changes

At the contact layer, zero Ψ removes the explicit material loading and area force on the transverse component. The radial term still acts on it. The spring can move energy locally. [DentMomentum](DentMomentum.lean) uses the lensing library's reverse-link identity to cancel its total projected impulse over any finite region containing the three-site strip and its full C19 rim. Both endpoints of every contributing link are counted. [DentForce](DentForce.lean) supplies the remaining signed term.

For the lensing library's momentum K, the transverse change relative to the reference is exactly

```text
ΔK = (3 a² / 19¹⁰) [361 − (a² + c²)]⁵
c  = 19 − 409/6859
```

The criterion in `towardIff` is strict. For a nonzero incident amplitude the excess is inward exactly when the combined density at O is below 361. At equality it vanishes. Above 361 it is outward. The same axial dent can give opposite responses because the probe contributes to the density.

| Test | Result |
|---|---|
| Unit amplitude, sufficiently small positive wave numbers | Initial forward projection is positive and unchanged at the crossing. Initial sideways projection is zero. The control remains straight. |
| Unit amplitude, exact bound | 1.568 × 10⁻¹² < ΔK < 1.569 × 10⁻¹² in the native projection normalization. |
| Amplitude 2, sufficiently small positive wave numbers | Forward input is positive. The transverse excess reverses sign at the same axial c. Each comparison still matches material energy. |

These are finite signed impulses. The prepared widths and two-sample phase data affect what is being tested. Neither amplitude is an SI light intensity.

## What this establishes for dark matter

The material contribution alone does not determine this finite optical measurement. A difference in the substrate can produce an additional inward response. The comparison deliberately leaves χ energy unmatched. Equal gravitating mass, a residual source after complete material departure, an inhabitant's measured angle, a mass-calibrated lensing surplus and a sustained halo remain unproved. The sign reversal rules out using axial dent depth alone as a universal attraction test.

**Dark Matter V3 closure.** See the [red-team decision](RED_TEAM.md) and [regional check](RegionalCheck.lean). The remaining finite inference test compares the signed regional estimate to the energy reconstructed on that same material history. The earlier matched crossing cannot supply its energy. The outgoing angle and continuum tests belong to Lensing. **REPRESENTATION AUDIT INCOMPLETE** for physical gravitational lensing.

## Equation lock

See [foundations](../FOUNDATIONS.md). Both site fields are complex triples. The notation L denotes the positive C19 difference sum with 6 face weights 2 and 12 edge weights 1. Products below use the cross-product representation equivalent to the imported exterior-area convention.

```text
χ₀ = κ = 19, B = 1, h = 1/19
G = L(χ × Ψ)
Ψ̈ = −(|Ψ|² + |χ|²)Ψ − (2/361) G × χ*
χ̈ = −[|Ψ|² + 3(|χ|² − 361)⁵/19⁸]χ − (2/361) Ψ* × G − 2 Lχ
q[n+1] = 2 q[n] − q[n−1] + h² acceleration(q[n]), q = (Ψ,χ)
```

Repository authority SHA-256 values on 18 December 2026

* `docs/framework_lock_v40_5.json` · `aa0c54a4adb7a4cc34732a7f4ed6f0c84dc24c1792cdfc629b66cb1da963bc76`
* `docs/LFM_CURRENT_FRAMEWORK_V40_5.md` · `57b5efb0c7a2121d3c7c0f8bdf1db5f8d5d82b0e47b166c90dded42c4a61cb33`
