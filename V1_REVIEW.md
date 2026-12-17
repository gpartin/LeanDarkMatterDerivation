# V1 review · What a local material wave can reveal

**Decision.** The local inference theorem is ready for formal review. A claim of extra long-range gravity fails for this witness. The repository name describes the research question.

## Design and failure criteria

Require a freely evolving v40.5 history, two unmarked χ launch layers, a local Ψ record, an independently calibrated static inverse and a comparison with the measured energy on the same history. Test the phase reversal, sensor precision, neighboring estimates and distant limit. Reject any imposed dent, sign-dependent estimator, field reset, replay, new term, simulated evidence or import of a result from another preparation as though it described this history.

The [action record](FOUNDATIONS.md) gives the equations, authority hashes and pinned source revisions. The mathematical target uses exactly those fields and an aligned, populated solution. The centered update is a recurrence used in proofs. No numerical trajectories are inputs.

## Checks on the whole development

| Challenge | Finding and disposition |
|---|---|
| Does local clearance establish a missing source? | [Two-site](EARLY_CONTROLS.md) clearance retains a large link cost. Counting only Ψ would overstate clearance. |
| Can a local dent survive the bond contribution? | The [planar](LATER_DEPARTURE.md) signed projection has a surviving local contribution. Subtracting that projection is an accounting identity. Both forces remain live. |
| Does the 3D patch imply a central halo? | The [three-axis](STAGE2_SIGNAL.md) result has deeper outer readings. The monotone central excess test fails for that preparation. |
| Does an outgoing front imply evacuated matter? | In the [one-site](POINT_LAUNCH.md) example the center still carries over 98% of its initial phase charge at the two readings. Phase charge alone cannot identify visible mass. |
| Were those histories combined? | No. The inference uses a different aligned preparation. Its exterior area vanishes and its Ψ phase charge is locally conserved. The χ spring couples sites. The result gives no example of matter crossing the central site during this clock comparison. |
| Is the positive result built in? | The two initial Ψ layers deliberately arrange a return to the reference Ψ amplitude. The perturbations +5 and −5 were chosen to exhibit opposite signs. Neither χ history nor a bias inequality is an input. The inequalities follow from the two energy slopes, the clock slope and strict derivative margins. No prevalence claim follows. |
| Is the estimator fitted to the signal? | The ordinary C19 inverse follows from the imported weak response. Matching the ordinary point amplitude to an energy derivative is a cross-check. It never sets the transient reading. The reference is linear, so the conclusion concerns applying this particular estimator off equilibrium. |
| Is the energy comparison independent? | The central native energy includes the motion of both fields, potential and allocated bonds on the specified two-layer pair. Both comparisons use the same control energy. Local energy above a populated background need not equal total mass or visible matter. |
| Does the observer directly look up χ? | The [scalar proof](LeanDarkMatterDerivation/Intensity.lean) uses only local Ψ intensities and squared increments in native units. The [ratio proof](LeanDarkMatterDerivation/Receiver.lean) uses a proved background intensity and cancels common complex gain. Both yield the same answer. |
| Could the clock stop? | Signed successive-sample area is conserved and strictly positive in the admitted preparations. The gravity clock is a reconstructed magnitude. The imported ordinary histories even admit a common χ phase step. A phase-counting clock alone would need a different argument. |
| Does a synchronized remote measurement enter the witness? | At release all neighboring reference clocks equal the local earlier clock. Only the central estimate can use this shortcut here. The spatial sum is an external mathematical diagnostic. |
| Is the whole record ambiguous? | The reconstructed clock fields coincide at release. The raw complex records distinguish the preparations. The loss occurs when the observer compresses the data to the two clock values. |
| Are exact real numbers essential? | [Margin](LeanDarkMatterDerivation/Margin.lean) and [VersionOne](LeanDarkMatterDerivation/VersionOne.lean) give an open neighborhood for the ratio report. For a fixed small launch s, the allowed absolute report error is strictly less than the smaller of two gaps. One gap is the common estimate minus twice the positive-phase energy increase. The other is the negative-phase energy increase minus the common estimate. The sample radius can depend on s. This gives no uniform resolution, independent kinetic noise bound, timing jitter or noisy site selection guarantee. |
| What does the outside observer infer? | The 18 neighbors exactly cancel the central estimate. Compact differences have zero extra inverse-distance coefficient at every fixed finite update. This limit says nothing about a joint limit of distance and travel time. No extra distant source survives this test. |

## Formal boundary

The [stage map](STAGES.md) links the proofs. Start with `Dent.Inference.scalar_witness`, then inspect `scalar_history`, `material_window`, `material_clock_inference`, `calibrated`, `sum_zero` and `zero_tail`. The record uses four consecutive local samples in a marked window. A physical device to acquire and retain them, a model of detector backreaction, and an operational identification with orbital or lensing mass remain outside V1. The theorem does not assign a cosmological fraction.

Lean 4.36.0 and the pinned Lake manifest were used. Running `python verify.py` built and audited all 59 production modules including the root. Every dependency returned by the compiled-declaration audit was among `propext`, `Classical.choice`, and `Quot.sound`. These checks concern logical dependencies. LeanPool [merged the V1 submission](https://github.com/LeanPool/lean-pool/pull/1404) on December 17, 2026. Independent physics review remains separate.

G. D. Partin directed the problem and chose the framework. AI produced most Lean code and the review draft. The core and gravity libraries supply the action and ordinary calibration. The new result concerns the transient inverse problem.
