# Residual dent and material probe

## Design review before calculation

Test the prediction that a probe transfers inward toward a freely generated residual χ dent. Use the [locked v40.5 equations and hashes](FOUNDATIONS.md), the [two-component Ψ sector](LeanDarkMatterDerivation/Duo.lean), the V1 pulse with B = 0 in the launch function, and a matched source-free comparison. The launch parameter B is unrelated to the kinetic coefficient.

* Derive a sign criterion allowing complex, evolving χ and a nonzero source. Distinguish the aligned-phase case from the general one. Include every face and edge crossing the plane behind the departing source. Keep the earlier and later signed transfers.
* Test the criterion on the actual V1 release data and on a freely prepared pair from flat χ with the probe present from the outset. State any adjustments to initial quadratures. Check the support of the departed carrier and retain the probe reaction. Compare a probe matched at release with identical initial probe data.
* No new field, simulation, external force, resets, fixed χ or ignored compensating bonds. All comparisons must use the same native update. No choice of initial data based on the resulting sign.
* This tests an initial material phase-charge response. A finite cut current is distinct from acceleration, continued attraction, regional excess or a calibrated continuum gravitational effect. The lattice labels locate the cut for the proof.

## Answer

The naturally generated V1 dent admits **net inward probe phase-charge transfer**. The sign survives every crossing bond and a control with exactly the same two initial probe layers. This measures redistribution of the conserved probe quantity in the transverse sector. The probe already straddles the interface. The result does not establish acceleration of a distant body.

[WakeWitness](LeanDarkMatterDerivation/WakeWitness.lean) connects the launch to the measured quantity. [WakeResult](LeanDarkMatterDerivation/WakeResult.lean) supplies the strict inequalities. All statements below use the `Dent.WakeTest` namespace.

## Direction rule

Use p and u for the source and probe components of the native Ψ and c for the active component of χ. Both Ψ components feed back on χ. At a bond from inside site i to outside site j, let

```text
C = conj(cⱼ) cᵢ
P = conj(uⱼ) uᵢ
D = Re(C) [−Im(P)] − Im(C) Re(P)
```

[The exact identity](LeanDarkMatterDerivation/WakeCriterion.lean) gives inward transfer as h² (2/361) w D, where h = 1/19. Use the fields advanced by the original centered update when predicting the next current. An arbitrary site's charge increases exactly when the weighted sum of D over all its incident bonds is positive (`gain_iff`). Across the tested plane the corresponding test is a positive weighted sum over the crossing bonds (`condition`). Both the phase of χ and the phase of the probe matter. A lower χ magnitude alone is insufficient.

For two equal, isolated, in-phase probe samples of real amplitude t > 0, equal previous real parts, equal positive advanced imaginary parts and an advanced χ correlation that is real and positive, the rule simplifies. Under the pair curvature identities of `pair_threshold`, the inward sign is equivalent to

```text
(409/361) (|cⱼ|² − |cᵢ|²) > |pᵢ|² − |pⱼ|².
```

Here c and p are at the current layer. The real-part response difference is h²t times the left side minus h²t times the right side. The factor is 1 + 2·24/361. Each site sees total C19 weight 24. The real parts of the reciprocal pair terms cancel in the difference. Equal or zero source load makes the lower-χ side favorable under these hypotheses. The measured V1 dent is complex, so its proofs use the **full** rule, including the phase term.

## A source that moves away

Use the V1 sites O = (0,0,0) and R = (1,0,0). The outside sample W = (−1,0,0) lies behind O. [The existing pulse](LeanDarkMatterDerivation/Launch.lean) has amplitudes 1 and −i at O and R. Its entire two-layer carrier phase charge of 4/361 moves from O to R. At release, p vanishes everywhere with x ≤ 0 (`gone` in [WakeSource](LeanDarkMatterDerivation/WakeSource.lean)). Its earlier value at O is nonzero. A node of p does not establish zero kinetic energy or permanent clearance.

The unprobed release has c(O) = 19 − 409/6859 − 4i/6859 and c(W) = 19. The actual free launches with a probe lower both by the same real 405/6859. This follows from the probe's own force and backreaction. [WakeMotion](LeanDarkMatterDerivation/WakeMotion.lean) proves that O remains lower in magnitude in both comparisons.

At the release layer, the direct source term in the probe force contains |p|². Both source contributions to the local χ response also vanish there because they contain |p|² or conj(p). This is true even if a neighboring site still carries the source. [WakeCoeff](LeanDarkMatterDerivation/WakeCoeff.lean) uses this fact only on the two planes where it was proved. The χ spring and the probe area force retain all their neighbors. In the release-matched comparison the local probe history and older χ agree, so the difference in this response enters through χ. This does not exclude prior interaction or influence from χ at R.

## Three comparisons

For the fully coupled cases, [WakeInput](LeanDarkMatterDerivation/WakeInput.lean) defines both initial layers with χ = 19 everywhere. The unit probe occupies O and W at layer 1 with phase −i. The older carrier layer includes a real correction parallel to the V1 carrier, −h²|u|²p. This cancels the extra launch load in the first carrier update and preserves its phase charge (`departure`). It is an initial-data choice. After launch both fields evolve freely. No adjustment is applied to committed layers.

1. **Identical initial probe.** Both runs have exactly the same probe data at layers 0 and 1. At release the source has shifted the O sample from 1 to 1 + i/361. The earlier outward transfer is counted. This is the primary comparison.
2. **Matched at release.** The older probe quadrature includes the initial local source correction. This makes the probe samples equal across runs at layers 1 and 2, isolating the substrate response. The initial probes at layer 0 differ. The pulse and the control each obey the free equations from flat χ.
3. **Unprobed V1 data.** Start a separate free probe problem with the original V1 release and previous source and χ layers, and a matched probe pair. This asks what that already-generated profile does. It does not give a single history with the probe present from the original V1 launch.

The control in each case has no source. It begins with one unit of probe phase charge on the inside and retains one unit at readout. The reported quantity is the change relative to that control, in native phase-charge units. The displayed endpoints are strict bounds.

| Preparation | Release current | Next current | Net gain inside |
|---|---:|---:|---:|
| Identical initial probe | (−0.000030068, −0.000030067) | (0.000055327, 0.000055328) | (0.000025259, 0.000025261) |
| Matched at release | (0.000000339, 0.000000340) | (0.000079446, 0.000079447) | (0.000079785, 0.000079787) |
| Unprobed V1 data | (0.000000340, 0.000000341) | (0.000080597, 0.000080598) | (0.000080937, 0.000080939) |

## Why the transfer is net

[WakeCut](LeanDarkMatterDerivation/WakeCut.lean) starts with the infinite plane from x = 0 to x = −1. [WakeSupport](LeanDarkMatterDerivation/WakeSupport.lean) proves that only nine inner sites can contribute in this window. At each one, directions 1, 6, 7, 10 and 11 cross the plane. All 45 terms enter with their signs, including zeros.

[WakeBalance](LeanDarkMatterDerivation/WakeBalance.lean) reuses the V2 internal-bond pairing and the local two-layer continuity equation. The inner patch contains every contributing site with x ≥ 0 in this window. Internal transfers cancel. The gain across the cut equals the change in the sum of Im(conj(uⁿ) uⁿ⁺¹) on that side. [WakeValues](LeanDarkMatterDerivation/WakeValues.lean) and [WakeScale](LeanDarkMatterDerivation/WakeScale.lean) clear the denominators and check the bounds by exact kernel reduction. The total compares layers (1,2) with (3,4) in the two flat launches.

## Return of the carrier

The [Stage 3 follow-up](COLLECTIVE_MEMORY.md) checks the identical initial probe history. The layer-2 zero is followed by a large layer-3 rebound. The dent survives after accounting for the direct carrier increment at layer 4. The probe transfer above therefore includes a history with appreciable returning source activity.

## Scope and reproduction

This answers a different question from the [ring comparison](RING_PLANE.md), which varies circulation while keeping a source present in both cases. Here the control removes the source. The result does not establish an excess over the ordinary source's gravitational effect. It does not demonstrate sustained motion, a bound halo, an internally calibrated acceleration or a continuum law. The cut and layer labels are lattice diagnostics. A transfer of signed phase charge is distinct from translation of a localized object.

Run `python verify.py` for the complete build and declaration audit. The central results are `condition`, `gain`, `history_departure`, `phase_test`, `release_pair` and `witness`.
