# V2 submission review · C19 clock inference

[LeanPool PR #1414](https://github.com/LeanPool/lean-pool/pull/1414) merged the V2 extension into [C19ClockBias](https://github.com/LeanPool/lean-pool/tree/8288221d850d9585167be84290e20aabb8447b7b/LeanPool/C19ClockBias). The project card points to the [submitted owner snapshot](https://github.com/gpartin/LeanDarkMatterDerivation/tree/34b308e4577e994d96ac55c60df7e257d4cfa790). This repository also keeps the broader research proofs. The [v40.5 action and dependency pins](FOUNDATIONS.md) remain unchanged.

## Significance relative to V1

[V1](https://github.com/LeanPool/lean-pool/pull/1404) established local clock reconstruction, opposite local errors and spatial compensation in an aligned family. V2 introduces a transverse time-dependent reconstruction, an exact regional and temporal sum rule, a finite-support example where the signed error survives the full spatial sum, and a persistence obstruction valid for arbitrary finite initial data in the transverse sector. These are substantive new mathematical statements. The sign test on the reloaded probe is a supporting application.

## The ten public statements

The [merged submission](https://github.com/LeanPool/lean-pool/blob/8288221d850d9585167be84290e20aabb8447b7b/LeanPool/C19ClockBias/Submission.lean) uses the following results. V1 names are under `Dent.Inference` and V2 names under `Dent.Dynamic`.

| Version | Theorem | What the proof establishes |
|---|---|---|
| V1 | `scalar_read` | Three samples recover the cycle clock when the middle amplitude is nonzero. |
| V1 | `material_window` | The material readout works for sufficiently small positive perturbations. |
| V1 | `scalar_witness` | The same inferred source can overestimate one energy increase and underestimate another. |
| V1 | `zero_tail` | At each fixed finite layer the extra asymptotic inverse-distance coefficient vanishes. |
| V2 | `clocks` | Three material intensities and two coherent sum intensities recover the instantaneous radial loading. |
| V2 | `audit` | On a calibrated free history the material record and temporal beats recover native site energy. |
| V2 | `local_balance` | The signed difference separates into endpoint, boundary and stored terms. |
| V2 | `criterion` | A finite sum is positive exactly when the initial reserve exceeds the final reserve plus accumulated costs, in a box containing the support and rim. |
| V2 | `opposite` | Two preparations have identical source readings and opposite total errors in every origin-centered box of radius at least one at the sample. |
| V2 | `no_floor` | For finite initial support the full regional error eventually falls below any fixed positive floor after any proposed start. |

## Changes from review

Vasily Ilin refined the [project description](https://github.com/LeanPool/lean-pool/commit/6ab29a296575555bbf25aacbc345cb6623b23913) and [proofs and metadata](https://github.com/LeanPool/lean-pool/commit/b6baaa8acd2693978f7a58d5c22b6619b5fb7bb1). In the aligned example at release, the inferred central source cancels against the inferred neighboring shell. This cancellation concerns the sum of inferred sources. The comparison with independently reconstructed energy is a separate calculation.

* [TransverseEnergy](LeanDarkMatterDerivation/TransverseEnergy.lean) shares `powerAt`, `onsiteEnergy` and `siteKinetic` across the native and measured calculations. The expanded `Dent.WakeTest.Budget.transverse` follows from `transverse_energy`.
* [DynamicLedger](LeanDarkMatterDerivation/DynamicLedger.lean) exposes both area gradients and the substrate spring in `Dent.Dynamic.partition`. The earlier `Dent.Rows.partition` remains available. The directed difference reuses the original regional flux.
* `zero_transfer_of_equal_power` permits phase changes across the cut. `zero_edge_of_zero_material` requires only the two material rows to vanish on both ends of crossing bonds. The original `zero_transfer` and `zero_edge` retain their previous hypotheses as corollaries. [Audit](Audit.lean) checks sign reversal and arbitrary boundary substrate values.
* [DynamicFinite](LeanDarkMatterDerivation/DynamicFinite.lean) and [DynamicPulse](LeanDarkMatterDerivation/DynamicPulse.lean) use the weaker boundary conditions. The pulse gap uses the common excess definition.

See [the measurement assumptions and limits](DYNAMIC_INFERENCE.md). The signed inference error alone does not establish an extra inward force or a dark matter halo.

## Local verification · December 18, 2026

The acceptance checks were a full build, a compiled axiom audit, preservation of the original results, and agreement with the ten merged statements. No simulation, change to the action or new axiom was used.

* `python verify.py --packages=.lake/package-overrides.json` passed with the shared C19 workspace. All 210 modules were covered. The only allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. Existing module-import warnings were confined to unchanged files and dependencies. With a standalone checkout use `python verify.py`.
* Relative to the submitted owner snapshot, all 209 original modules and all 1,297 theorem and lemma headings remain. The new module and four additional results bring those counts to 210 and 1,301. The compiled comparison found no missing public declarations or changes to authored theorem type fingerprints.
* Five compiler-generated equation fingerprints changed. Lean checked by reflexivity that the old definitions of `account`, `current`, `energyData`, `measure` and `transfer` agree with their replacements. The same check passed for `gap`.
* Lean checked the ten statements in the merged submission against the owner theorems with local namespace qualifications. The owner library continues to build independently of LeanPool.

## Original submission scope

Local counts below use newline counts in project mathematical source files, excluding the top-level entry, audit and dependencies. The baseline is the [V1 source pin](https://github.com/gpartin/LeanDarkMatterDerivation/tree/ff3e89c54ff99c53441060fed1d428f45a967e46). These are development counts, not final Pool import counts. Declaration counts are textual theorem and lemma headings.

| Scope | Files | Lean lines | Theorem and lemma headings |
|---|---:|---:|---:|
| Dynamic measurement and finite-region proofs | 9 | 803 | 52 |
| Recovery, reloading and dynamic work together | 32 | 2,538 | 177 |
| All new mathematical files since the V1 source pin | 150 | 11,403 | 848 |

At submission the untrimmed DynamicVerdict dependency tree reached 206 local modules and 16,304 lines. The broader work since V1 included 69 explicit option settings across 44 files. The nine new dynamic modules had none. LeanPool received a focused extraction with its own naming and imports. This repository retains the earlier witness tests and supporting lemmas.
