# LeanDarkMatterDerivation

**Paper 45 v40.5 / FlatV37 · December 16, 2026 · Stage 1 partially proved**

Can ordinary moving matter leave a depression in χ after it has gone, large enough for a substrate observer to infer an extended excess of gravitating matter?

## What Lean establishes

An initially undented lattice can develop a dent as a conserved Ψ phase charge crosses a face. The dent continues to deepen for another update. In one prepared launch the starting site has zero Ψ on both subsequent layers. **The surrounding load is the problem.** The bonds connected to that site then account for more energy there than the whole local reading before the site cleared.

[Combined result](LeanDarkMatterDerivation.lean) · [Proof stages](STAGES.md) · [Action, pins and populated reference](FOUNDATIONS.md)

| Required result | Status |
|---|---|
| 1. A matter concentration dents χ and leaves | Dent creation, phase transport and single-site Ψ clearance proved. Independent clearance of a region still open. |
| 2. An extended dent survives departure | Exact accumulation formula and a two-reading local field contrast proved. No extended, quiet measurement window yet. |
| 3. An internal observer infers a spatially extended excess | Open. The ordinary-source gravity calibration has a different background. |
| One history satisfying all three | Open. No halo or physical dark-matter result claimed. |

## Reading the proof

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
