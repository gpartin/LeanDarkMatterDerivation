# LeanDarkMatterDerivation

**Paper 45 v40.5 / FlatV37 · December 17, 2026 · Two spatial preparations compared**

Can a passing concentration of matter leave a depression in χ that an observer could mistake for an extended excess of gravitating matter?

## What Lean establishes

**A disturbance launched at just one site sends a front outward and leaves the deepest χ dent at the center.** On layers 3 and 4 the center is more than 60 times as deep as any other positive dent. Over 98% of the initial phase charge is still at the center. The two-layer Ψ load exceeds twice the deficit at both readings in native units. This preparation fails the clearance test.

For any fixed finite observation window, the point launch has a bound on the ratio of the central deficit to the remaining load for sufficiently weak amplitudes. The bound may change with the window. [Single-site launch and proof](POINT_LAUNCH.md) · [Combined result](LeanDarkMatterDerivation/PointResult.lean) · [Finite-horizon theorem](LeanDarkMatterDerivation/Tail.lean)

The earlier three-axis preparation gives relative clearance on a 27-site region but a deeper outer dent. The two results cannot supply the required central contrast and clearance on the same history.

[Stage 2 analysis and bounds](STAGE2_SIGNAL.md) · [Combined theorem](LeanDarkMatterDerivation/Signal.lean) · [Stage 1](LATER_DEPARTURE.md) · [Proof stages](STAGES.md) · [Action and dependencies](FOUNDATIONS.md)

| Required result | Status |
|---|---|
| 1. Dent creation and departure | Proved for a field current and relative clearance, including on the three-axis preparation. Identification with physical moving matter remains open. |
| 2. Extended persistence | Proved for three phase-tagged field records on a complete finite patch. Separating a lasting wake from a passing disturbance and establishing a usable internal measurement window remain open. |
| 3. An internal observer infers excess mass | Open. The sign test excludes a central excess for the comparison above. |
| One history satisfying all three physical claims | Open. |

## Earlier proofs and controls

1. [Base](LeanDarkMatterDerivation/Base.lean) proves the reduced formulas solve the infinite-lattice action against **all** complex variations. [Flow](LeanDarkMatterDerivation/Flow.lean) derives the local phase balance including time-dependent χ.
2. [Launch](LeanDarkMatterDerivation/Launch.lean), [Passage](LeanDarkMatterDerivation/Passage.lean) and [Witness](LeanDarkMatterDerivation/Witness.lean) give two compact initial preparations and their freely evolving histories. The bare pulse and the shaped pulse have the same charge transfer.
3. [Clearance](LeanDarkMatterDerivation/Clearance.lean) and [Wake](LeanDarkMatterDerivation/Wake.lean) test for rebound, surrounding load, spatial support and the gravity library's magnitude reading. [Memory](LeanDarkMatterDerivation/Memory.lean) sums the full force difference over any finite interval.
4. [Energy](LeanDarkMatterDerivation/Energy.lean) and [Return](LeanDarkMatterDerivation/Return.lean) check the cost against the gravity library's own local energy allocation.
5. [Bath](LeanDarkMatterDerivation/Bath.lean) verifies the separate first-step calculation on the populated gravity reference. Its result cannot be spliced into the vacuum history.
6. [The planar construction](LATER_DEPARTURE.md) gives two later readings on a 5-by-5 patch. The local terms account for 3–4% of the inward projection on layer 4 and 0.8–0.9% on layer 5. Those fractions apply only to that preparation.

## Verification

Use the pinned toolchain and dependencies in the Lake manifest. From this directory run

```sh
python verify.py
```

The verifier builds the project, checks coverage of the compiled proof modules and rejects placeholders, custom axioms and dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The verifier and audit are adapted from the pinned LeanGravityDerivation. This checks formal deductions and dependencies. Whether the defined quantities suffice to identify moving matter is a separate physical question.

The target is a finite existence result in the spirit of [Dark Energy v1](https://github.com/gpartin/LeanDarkEnergyDerivation/blob/a17b8326a6982231586fd0cad19fa6befad17b45/README.md). All examples use exact identities and inequalities. No simulations, trajectory replays, galaxy fits, prescribed halos, additional fields or changes to the equations enter the proof.
