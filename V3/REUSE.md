# Reusing parallel proofs

**Use one owner per theorem and one downstream proof per combination.** Keep Dark Matter V1/V2 and Lensing independently buildable. V3 lives in the downstream [Dark Matter proof folder](README.md). It can import both branches without either upstream library importing the other.

## Shared results for the compact launch

* [CenterRows](CenterRows.lean) generates `dataAt n` in place of the individual columns `w0` through `w37`. The previous recurrence proofs for layers 2–37 are instances of `checkedSteps` at indices 0–35. [CenterLift](CenterLift.lean) replaces the layer proofs `c0` through `c37` with `certifiedHistory`. Both the optical and regional arguments consume it.
* The launch uses `Dent.Compact.enclosure` and `mem_box`. The V1 lift and the forward calculation use `Dent.Spatial.materialLaplacian`. Both use the same integer stencil and its real cast. The regional curvature sums `Dent.Dynamic.bondDifference`.
* [RegionalEnergy](RegionalEnergy.lean) specializes `Dent.WakeTest.Budget.transverse` using the field identity also used for the observer. The research proof keeps the extra quiet layers and sign result needed for the optical detector. The [combined result](RegionalSurplus.lean) uses `regionalSurplus` directly.

## Reproduce this comparison

Use sibling checkouts `LeanDarkMatterDerivation` and `LeanLensingDerivation` with Lean 4.36.0 and their manifest dependencies. The V3 directory must be present in the dark matter checkout. The following pins identify its upstream inputs.

| Provider | Revision or location | Reused content |
|---|---|---|
| Dark Matter | `0f34d373678f5fc92211c49ebe38862cd8477119` | [DynamicPulse](../LeanDarkMatterDerivation/DynamicPulse.lean) · crest, area sum, original axial response |
| Lensing | `330cf96f23d1d8394564776c45533498a5e6c3d8` · local tag `v3.0.0-research` | [Native](../../LeanLensingDerivation/LightDeflection/Native.lean) · free unrestricted evolution. [CarrierEnergy](../../LeanLensingDerivation/LightDeflection/CarrierEnergy.lean) · transverse force split. [GlobalImpulse](../../LeanLensingDerivation/LightDeflection/GlobalImpulse.lean) · signed projection. [SpringBoundary](../../LeanLensingDerivation/LightDeflection/SpringBoundary.lean) · cancellation. |
| Maxwell | `8ba1c40fa36fa88d01a8c658680f2f33d920c64f` | [Carrier](../../LeanMaxwellDerivation/LeanMaxwellDerivation/Carrier.lean) · native wave, mode and phase construction |
| Gravity | `dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d` | [Stage2](../../LeanGravityDerivation/LeanGravityDerivation/Stage2.lean) · native forward energy |
| C19Core | `256162ba4119650411258c4776638458ad21a481` | Geometry, full action and incident variation through the providers |

From the Dark Matter root run

```sh
python -X utf8 V3/verify.py
```

[The verifier](verify.py) checks the provider source trees against the pins, compares shared manifest revisions, checks local path override revisions, builds both entry modules and compiles the V3 modules with warnings treated as errors. The final [audit](AuditV3.lean) checks coverage and transitive axioms of every V3 declaration, including unused ones. It explicitly checks the imported interface. The parent `verify.py` remains the independent V1/V2 check. Until the lensing pin is available remotely, reproduction requires access to that local revision.

## What belongs where

| Owner | Responsibility | Downstream use |
|---|---|---|
| C19Core | Action, geometry, state, common update identities | One mathematical definition shared by all branches. Promote general lemmas only after removing experiment-specific assumptions. |
| Maxwell | Incident wave, polarization, phase, dispersion | Prove an aperture matches actual carrier samples. Identify any material or boundary change. |
| Gravity | Energy normalization and independently calibrated source response | State whether the comparison matches Ψ energy, substrate energy, or the entire source. |
| Lensing | Carrier flux and momentum, aperture cancellation, outgoing direction tests | Generalize the measurement lemmas to arbitrary native histories where possible. Keep the populated point-source theorems scoped to their launch. |
| Dark Matter | Source history, dent construction and matched controls | Demonstrate which observer quantities change with the source history. |
| V3 | Theorems joining those exact inputs | Verify the same preparation, time interval, observable and normalization across every reused result. |

## Proof inventory and handoff

1. [DentBridge](DentBridge.lean) imports the two leaf modules. `centre`, `wet`, `dry` and `v2Depth` check the layer labels and source response. `rebound` keeps the material velocity.
2. [DentMomentum](DentMomentum.lean) imports the shared preparation. `noSpring` and `pointProjection` cover arbitrary sufficiently wide apertures. The antisymmetric sum must count both orientations.
3. [DentForce](DentForce.lean) isolates the fifth-power contribution and retains the native spring. The proof uses `Carrier.kickSplit`.
4. [DentProbe](DentProbe.lean) identifies the incident samples and supplies a nonempty range of wave numbers. It can proceed alongside the two preceding proofs.
5. [DentSignal](DentSignal.lean) combines the force and the projection. `ordinary` checks the energy in precisely the interval used to infer the change.
6. [DentResult](DentResult.lean) packages the hypotheses and conclusions in `CrossingResult`. `opticalWitness` and `impulseBounds` are the positive results. [DentSign](DentSign.lean) contains the general signed difference, the exact threshold and the stronger-probe counterexample.

The lensing theorem `weakPersistence` requires its two-site launch in a positive, populated background. V3 has different support, χ near 19 and a layer with zero Ψ. Applying the published equivalence to this example would bypass its hypotheses. The next reusable component is the general parity and signed-energy argument with explicit assumptions on the history and the cut. The dark matter proof must discharge those assumptions for its own source.

## Delayed probes and central residual

[The original delay theorem](DentDelays.lean) and [the central example](CenterDelays.lean) share the diagonal first-arrival proof and signed observable. The central example uses the V1 axis and pair lift through [Signal](../LeanDarkMatterDerivation/Signal.lean), with a new compact launch. Its [coefficient rows](CenterRows.lean) are checked by the kernel. The main theorem `DentOptics.Delay.Center.centralDelays` quantifies over a single material amplitude for all three trials. Reuse [the local decomposition](CenterContrast.lean) for other free histories with these probes. Its strict dominance inequality is specific to this preparation. [The proof report](CENTER.md) gives the precise interval and units.

## Review protocol for future parallel work

* Before opening a proof, search the provider modules and the shared index for the mathematical object, aliases and exact hypotheses. Use `#check` in the consumer environment. Record matches, incompatible premises and the missing implication.
* Give each reusable theorem a stable qualified name, a minimal import, a revision, explicit units and quantifiers, a claim limit and a small consumer check. Keep the full proofs in the owner repository. Assign each dependency change to its owner.
* For a shared revision change, build the affected consumers before moving their pins. Check for a shared Lean version, identical transitive dependencies and unchanged theorem statements. Preserve earlier named results as corollaries when generalizing.
* Record successful results and counterexamples together. Require a single composite theorem to carry the same history through every stage. A pair of separate existence proofs can describe different histories.
* Keep the published LeanPool projects independent. Prepare a downstream submission only after the upstream revisions can be reproduced and the stated proof boundary has passed separate review.
