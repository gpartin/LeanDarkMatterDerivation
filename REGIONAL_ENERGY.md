# V2 Stage 4 · What does the clock signal count?

The Stage 3 dent produces a positive, increasing estimate at each reading. Even six times that estimate is below the energy increase in the same region. Lean proves this for the original inference rule. The [follow-up review](V2_CALIBRATION.md) checks the appropriate weak reference and the live response separately.

## Fixed comparison and checks

Use the [Stage 3 history](COLLECTIVE_MEMORY.md), `runProbe true true`, and its original probe-only control, `runProbe false true`. Both start with χ = 19 on the first two layers. Keep the same 19 sites, the same directed bonds, and all three planned readings. The [v40.5 equations and authority hashes](FOUNDATIONS.md) are unchanged. No simulation, new source, force, clipping, refit or change to the launch enters the proof.

An excess requires the signed regional estimate to exceed the full regional energy difference for that reading. Both quantities subtract the same control. The intervals are strict bounds in native units.

| Layer | Inferred amount | Added regional energy |
|---|---:|---:|
| 2 | 23.856–26.617 | 362.57–362.58 |
| 3 | 50.064–55.384 | 409.58–409.59 |
| 4 | 103.572–114.466 | 738.45–738.46 |

## How Lean connects the two sides

1. [Material records](LeanDarkMatterDerivation/MaterialClock.lean). Take Ψ power at each site and the two interference intensities ‖Ψᵢ + Ψⱼ‖² and ‖Ψᵢ − iΨⱼ‖² on each directed bond. Subtract the two individual powers and halve each difference to recover the real and imaginary parts of the overlap. These determine the Ψ contribution to the χ equation. Starting from the known flat layers, `recover` reconstructs χ at 2, 3 and 4 using records through 1, 2 and 3 respectively.
2. [Observer](LeanDarkMatterDerivation/Observation.lean). Given those records, `read_eq` recovers the clock ‖χ‖/19. The observer receives no later χ values or energy totals. By `report_eq` the signed inference equals the Stage 3 report. For gap = ‖χ_control‖ − ‖χ_source‖, it sums wᵢⱼ(gapᵢ − gapⱼ) over the 19 sites and their 18 outgoing neighbors and multiplies by 2D/χref. Internal contributions cancel.
3. [Field energy](LeanDarkMatterDerivation/CostIdentity.lean). Use the imported `nativeEnergy` at layers n and n+1. Include the source and probe components of Ψ, χ motion, local density terms, sixth-power well, exterior-area bonds and χ springs. Layer 5 supplies the forward kinetic term at 4. The regional energy can change as energy crosses its boundary.
4. [Exact inequalities](LeanDarkMatterDerivation/CostLast.lean). Integer identities for the committed fields clear the denominators. The Lean kernel checks each pair of signed bounds. [Magnitude bounds](LeanDarkMatterDerivation/ReportBound.lean) enclose the complex norms and use 42 < 2D/χref < 43. The interval widths come from inequalities. They are independent of sampling statistics.
5. [Conclusion](LeanDarkMatterDerivation/StageFour.lean). In `Dent.WakeTest.Budget`, `stage_four` proves 0 < observer n and 6 × observer n < expense n for every integer 2 ≤ n ≤ 4. The corollary `no_excess` rules out even equality. Run `python verify.py` with the pinned dependencies to build and audit the declarations.

## Interpretation

[The gravity calibration](LeanDarkMatterDerivation/Decoder.lean) is a first-order identity for a weak static source family on a populated background. Here `calibration_mismatch` proves that the starting clock equals 1 and exceeds χref/19. Applying the same rule is a precise test of its output. It does not establish an absolute physical mass measurement for this transient.

The records assume access to local intensities and interference, the initial preparation and a reference. The proof does not construct a distributed apparatus. Sites and layer numbers locate the comparison externally. No conclusion follows about later layers, sustained attraction, a continuum limit or a galaxy halo. **REPRESENTATION AUDIT INCOMPLETE** for physical gravity.
