# V2 submission review · C19 clock inference

**Recommendation.** Prepare V2 as an extension of [C19ClockBias](https://github.com/LeanPool/lean-pool/blob/main/LeanPool/projects/c19-clock-bias.yaml). Hold submission until the port passes LeanPool checks. A suitable title is *Material reconstruction and finite-region bounds for transient C19 source inference*. The completed contribution is a mathematical result about measurements and error. A dark-matter explanation would exceed its scope.

## Significance relative to V1

[V1](https://github.com/LeanPool/lean-pool/pull/1404) established local clock reconstruction, opposite local errors and spatial compensation in an aligned family. V2 introduces a transverse time-dependent reconstruction, an exact regional and temporal sum rule, a finite-support example where the signed error survives the full spatial sum, and a persistence obstruction valid for arbitrary finite initial data in the transverse sector. These are substantive new mathematical statements. The sign test on the reloaded probe is a supporting application.

The priority declarations for a reviewable port are `Dent.Dynamic.clocks`, `local_balance`, `criterion`, `opposite` and `no_floor`. Include the composite measurement and application only if the necessary dependency chain can be kept focused. Describe the three-layer sampling assumption and the independent energy convention. Do not label phase transfer as particle acceleration or an inference error as extra matter.

## Size and portability

The [contribution guide](https://github.com/LeanPool/lean-pool/blob/main/CONTRIBUTING.md) treats new imports below 1,000 Lean lines as exceptional. It does not grant acceptance for exceeding a size threshold. The [code quality rules](https://github.com/LeanPool/lean-pool/blob/main/.github/CODE_QUALITY.md) distinguish existing-project changes from new projects. [Existing-project review](https://github.com/LeanPool/lean-pool/blob/main/.github/REFACTOR_REVIEW_RULES.md) focuses on maintainability. The maintainers decide the actual disposition.

Local counts below use newline counts in project mathematical source files, excluding the top-level entry, audit and dependencies. The baseline is the [V1 source pin](https://github.com/gpartin/LeanDarkMatterDerivation/tree/ff3e89c54ff99c53441060fed1d428f45a967e46). These are development counts, not final Pool import counts. Declaration counts are textual theorem and lemma headings.

| Scope | Files | Lean lines | Theorem and lemma headings |
|---|---:|---:|---:|
| Dynamic measurement and finite-region proofs | 9 | 803 | 52 |
| Recovery, reloading and dynamic work together | 32 | 2,538 | 177 |
| All new mathematical files since the V1 source pin | 150 | 11,403 | 848 |

An untrimmed import of DynamicVerdict reaches 206 local modules and 16,304 lines. That includes unrelated prior witness tests. Across the additional files since V1, 44 files contain 69 explicit option settings. The nine new dynamic modules have none. A direct copy of the research tree violates the Pool rules. The local source also uses owner-repository imports and headers that must be adapted.

## Before submission

1. Reuse the accepted V1 definitions wherever possible. Extract the small transverse action and finite-domain dependencies, removing accidental imports of earlier experiments. Preserve all local research proofs.
2. Port only the required declarations to the existing project. Use the accepted Pool library names, required headers and default compiler settings. Resolve warnings, per-module timing and proof-length limits. Recount just the final imported mathematics.
3. Pin the reviewed public source, state AI provenance, revise the existing project card and declaration summaries, preserve V1 challenges, regenerate indexes and verify the project, audits, metadata and challenge checks in the Pool workspace.
4. Review the resulting diff before opening a content PR. Local verification in the derivation repository does not establish Pool CI success or reviewer approval.
