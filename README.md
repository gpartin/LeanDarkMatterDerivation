# LeanDarkMatterDerivation

**Paper 45 v40.5 / FlatV37 · December 17, 2026 · Later field-level departure proved**

Can a passing concentration of matter leave a depression in χ that an observer could mistake for an extended excess of gravitating matter?

## What Lean establishes

A finite, prepared Ψ current can leave a patch with a χ dent while the local Ψ indicator and both types of incident bond energy are small relative to the dent. The proof covers two later readings on a 5-by-5 patch. It allows progressively weaker launches as the requested separation increases.

**Bond energy and bond force give different answers.** After accounting for the accumulated forces from the bonds, the local terms explain 3–4% of the inward χ projection on layer 4 and 0.8–0.9% on layer 5. The signed remainder is positive. The full dent depends heavily on the interactions.

[Later proof and precise limits](LATER_DEPARTURE.md) · [Final field theorem](LeanDarkMatterDerivation/Origin.lean) · [Proof stages](STAGES.md) · [Action and dependencies](FOUNDATIONS.md)

| Required result | Status |
|---|---|
| 1. Dent creation and departure | Proved for a field phase current and relative clearance. The earlier small pulse still fails immediate quiet departure. Identification with physical moving matter remains open. |
| 2. Extended persistence | Two readings on a finite patch. No long-lived three-dimensional halo or established measurement window. |
| 3. An internal observer infers excess mass | Open. A full ordinary-source comparison including the displaced field is required. |
| One history satisfying all three physical claims | Open. |

## Earlier proofs and controls

1. [Base](LeanDarkMatterDerivation/Base.lean) proves the reduced formulas solve the infinite-lattice action against **all** complex variations. [Flow](LeanDarkMatterDerivation/Flow.lean) derives the local phase balance including time-dependent χ.
2. [Launch](LeanDarkMatterDerivation/Launch.lean), [Passage](LeanDarkMatterDerivation/Passage.lean) and [Witness](LeanDarkMatterDerivation/Witness.lean) give two compact initial preparations and their freely evolving histories. The bare pulse and the shaped pulse have the same charge transfer.
3. [Clearance](LeanDarkMatterDerivation/Clearance.lean) and [Wake](LeanDarkMatterDerivation/Wake.lean) test for rebound, surrounding load, spatial support and the gravity library's magnitude reading. [Memory](LeanDarkMatterDerivation/Memory.lean) sums the full force difference over any finite interval.
4. [Energy](LeanDarkMatterDerivation/Energy.lean) and [Return](LeanDarkMatterDerivation/Return.lean) check the cost against the gravity library's own local energy allocation.
5. [Bath](LeanDarkMatterDerivation/Bath.lean) verifies the separate first-step calculation on the populated gravity reference. Its result cannot be spliced into the vacuum history.

The next construction should allow time for the packet to leave. Compare the local load and the surrounding bonds over a later interval, with no auxiliary drive. Increasing the initial cancellation at the center cannot solve the immediate rebound problem in this family.

## Verification

Use the pinned toolchain and dependencies in the Lake manifest. From this directory run

```sh
python verify.py
```

The verifier builds the project, checks coverage of the compiled proof modules and rejects placeholders, custom axioms and dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The verifier and audit are adapted from the pinned LeanGravityDerivation. This checks formal deductions and dependencies. Whether the defined quantities suffice to identify moving matter is a separate physical question.

The target is a finite existence result in the spirit of [Dark Energy v1](https://github.com/gpartin/LeanDarkEnergyDerivation/blob/a17b8326a6982231586fd0cad19fa6befad17b45/README.md). All examples use exact identities and inequalities. No simulations, trajectory replays, galaxy fits, prescribed halos, additional fields or changes to the equations enter the proof.
