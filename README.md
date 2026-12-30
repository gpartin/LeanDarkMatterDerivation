# C19 clock inference and finite-region bounds

**Research paper:** [read the preprint](papers/LeanDarkMatterDerivation.pdf) ([citation and manuscript license](papers/README.md)) | [Zenodo DOI 10.5281/zenodo.25642131](https://doi.org/10.5281/zenodo.25642131).

[Explore the research](https://emergentphysicslab.com/blog/dark-matter-part-2-can-a-whole-clock-map-overcount-energy) · [Support the lab monthly](https://emergentphysicslab.com/sponsor)

**Paper 45 v40.5 / FlatV37 · V1 and V2**

Can prior Ψ activity make a residual χ dent look like more gravitating matter than the present source accounts for?

## V3 · Regional overestimate and matched optical crossing

For a compact, freely evolving launch from flat χ, the [layer 37 theorem](V3/SURPLUS.md) bounds the static regional estimate between 49,034 and 49,035 times the positive forward energy in the same 19 sites. Both signals vanish in the weak limit. The estimate is negative on the two preceding layers.

The [V3 optical proof](V3/README.md) compares two free histories with identical material fields through layer 3. A prepared finite Maxwell sample acquires extra inward transverse momentum during one crossing at unit amplitude. The sign reverses at amplitude 2. This concerns the projected carrier impulse. The substrate energies are allowed to differ, and an outgoing lensing angle and halo interpretation remain open.

The [downstream persistence proof](V3/PERSISTENCE.md) follows those same histories. The signed difference survives in the first two arrivals at every distance and fades to zero. The leading energy has zero limiting transverse slope. The direction of the slower bulk remains open.

The [wake and delayed pulse proof](V3/SUBSEQUENT.md) separates stored energy from sideways current. One update behind the first pulse, the second polarized sample has an outward reading in both histories. The dent reduces its outward response.

The [three delayed probes](V3/DELAYS.md) reuse the three-axis departure proof. The last contribution at the screen points outward at all three arrivals. The total link reading changes sign between arrivals 7 and 8, even with a two-layer bound on remaining matter.

The [central residual example](V3/CENTER.md) starts with flat axial χ. A different compact Ψ preparation gives a deeper centre than all 26 neighbours at layers 35, 36 and 37. In three separate trials the first-contact readings and final increments are inward. The axial contribution dominates the direct local Ψ term.

V3 has a [separate verification command and dependency map](V3/REUSE.md). It requires the lensing research checkpoint. The V1/V2 build below remains independent of it. V3 remains a separate historical replay against its exact original Dark Matter and Lensing checkpoints and the associated Lean 4.36 toolchain. It is not included in the active Lean 4.37 V1/V2 verification.

## V2 · Transverse histories

[LeanPool merged V2](https://github.com/LeanPool/lean-pool/pull/1414) into the existing C19ClockBias project. The [review record](V2_SUBMISSION_REVIEW.md) maps the ten public results and the changes by Vasily Ilin back to this repository.

Three consecutive material intensities and two coherent sum intensities determine the instantaneous radial source. The energy reconstruction uses spatial interference measurements and temporal beats. It starts with the live χ component equal to 19 everywhere on the first two layers. The material amplitudes can vary, and both fields evolve freely thereafter.

Two preparations give identical source readings but opposite total errors in every origin-centered box of radius at least one at the sampled step. For compact initial data, the signed error over the full growing region cannot remain above a fixed positive threshold forever. A finite surplus is possible. Sustained extra gravitational attraction remains open.

[Dynamic measurement and bounds](DYNAMIC_INFERENCE.md) · [V2 proof stages](V2_STAGES.md) · [Equations and pins](FOUNDATIONS.md)

## V1 · Aligned histories

For one prepared family on the gravity derivation's populated background, the ordinary static clock estimator returns **more than twice the independently measured local energy increase**. Reversing the phase perturbation produces exactly the same clock readings with a larger energy increase than the estimate. The same dent can mislead in either direction.

At release, the inferred central source and the inferred sources on the 18 neighboring sites sum to zero. The central error relative to actual energy is a different quantity. At any fixed finite layer the disturbance has zero extra asymptotic 1/r coefficient. This example establishes a transient local inference bias under a specified measurement rule. It supplies no net distant mass or galaxy halo.

A local material wave gives the observer two readings of the gravity library's normalized χ magnitude. Four consecutive Ψ intensities and three squared changes suffice. The proof assumes the observer can record those quantities in native units. It establishes what the record determines, without constructing a separate device to acquire or store it.

[Stage 3 results and proof map](CLOCK_INFERENCE.md) · [Scalar witness](LeanDarkMatterDerivation/Intensity.lean) · [Red-team review](V1_REVIEW.md) · [V1 stages](STAGES.md) · [V2 regional tests and limitations](V2_STAGES.md) · [V2 nonaligned current, inward transfer and cancellation](NONALIGNED.md) · [V2 compact source and matched controls](COMPACT.md) · [V2 circulating source and isolated probe](RING.md) · [V2 detector response on layer 4](RING_RETURN.md) · [V2 whole-plane comparison](RING_PLANE.md) · [V2 residual dent and net probe transfer](RESIDUAL_PROBE.md) · [Action and pins](FOUNDATIONS.md)

| Required comparison | Status |
|---|---|
| Earlier Ψ loading changes χ | Proved with uniform initial χ on the gravity reference. |
| χ still differs when Ψ amplitude returns | Proved on one freely evolving history. Two-layer motion and bond energy are included. |
| Ordinary calibration versus actual energy | Proved for the local estimator and checked against an opposite phase control. |
| Local material readout | Proved for a marked window. The central estimate needs no distant synchronization. |
| Calibration and error | A second ratio readout cancels a common complex gain. A positive sample-error tolerance exists for each sufficiently small launch. |

The earlier transport and clearance results remain in the build. [Two-site](EARLY_CONTROLS.md), [planar](LATER_DEPARTURE.md), [three-axis](STAGE2_SIGNAL.md) and [single-site](POINT_LAUNCH.md) histories provide separate tests. No proof combines readings from different preparations to claim one physical event.

## Verification

Use the pinned toolchain and dependencies in the Lake manifest. From this directory run

```sh
python verify.py
```

The verifier builds the project, checks coverage of the compiled proof modules and rejects placeholders, custom axioms and dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The verifier and audit are adapted from the pinned LeanGravityDerivation. This checks formal deductions and dependencies. Whether the defined quantities suffice to identify moving matter is a separate physical question.

The target is a finite existence result in the spirit of [Dark Energy v1](https://github.com/gpartin/LeanDarkEnergyDerivation/blob/a17b8326a6982231586fd0cad19fa6befad17b45/README.md). All examples use exact identities and inequalities. No simulations, trajectory replays, galaxy fits, prescribed halos, additional fields or changes to the equations enter the proof.
