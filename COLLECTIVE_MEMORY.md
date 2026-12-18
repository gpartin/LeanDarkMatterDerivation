# V2 Stage 3 · Does the dent survive the return?

The [combined Lean theorem](LeanDarkMatterDerivation/StageThree.lean) is
`Dent.WakeTest.Memory.stage_three`. It establishes finite persistence
and replenishment on the identical-probe launch from the
[residual probe test](RESIDUAL_PROBE.md).

## Test fixed before interpreting the result

Use the [unchanged v40.5 equations, SHA-256 digests and dependency pins](FOUNDATIONS.md).
Require a compact initial disturbance, flat initial χ on both layers,
repeated signed Ψ transport, a two-layer check for a returning source,
and a positive signed response over the fixed center and 18 neighbors.
Check the first layer affected by the return. Require a positive residual
and a positive contribution from renewed loading separately. No simulations,
later injections, holding forces, field resets, edits to the recurrence,
or removal of unfavorable boundary terms enter this proof.

The two histories are `runProbe true true` and `runProbe false true`.
They have identical initial probe data. Only the former carries the source.
Both components belong to Ψ. Both interact with the same live χ in each
history. The reference measures the change relative to a probe alone.
The source phase is prepared for passage. No later reading is prescribed.

## What the pulse does

[Rebound](LeanDarkMatterDerivation/Rebound.lean) and
[MemoryFlow](LeanDarkMatterDerivation/MemoryFlow.lean) prove that both
launches have zero Ψ outside the box of coordinate radius two. Phase
charge flows from the center O to its face neighbor R on layer 1. On
layer 2 the total outward source current through the 19-site boundary
is strictly positive. On layer 3 there is again outward current from O to R.
The last claim concerns that bond. It gives no sign for the whole layer-3 cut.

The source component p vanishes at O on layer 2. On layer 3 its squared
magnitude exceeds 0.9997, compared with 1 at launch. The two-layer load
at the node, |p₂|² + |p₃ − p₂|²/h², lies strictly between 360 and 361.
A node alone would give a misleading impression of clearance.

## Separating old deformation from renewed loading

At every site let c be the complex χ component and u the probe component.
Let L be the weighted C19 difference, Lgᵢ = Σⱼ wⱼ(gᵢ − gᵢ₊ⱼ).
For a component v of Ψ define its direct increment on layer 3 by

```text
J(v) = −h² [ |v|² c + (2/361) conjugate(v) L(c v) ]     (all inputs at 3)
K    = c₄ − J(p)
     = 2c₃ − c₂ + J(u) − h² [ 3(|c₃|² − 361)⁵ c₃ / 19⁸ + 2 L(c₃) ]
```

The [ledger](LeanDarkMatterDerivation/MemoryLedger.lean) uses the actual
coupled fields throughout. K is an accounting quantity. It retains the
history, probe backreaction, well and spring. It is never committed as a
field. This subtraction isolates the immediate direct carrier increment.
It leaves indirect effects through earlier χ, adjacent sites and the probe
intact. The remainder is therefore broader than stored deformation alone.

At O, define the gap as the probe-only χ magnitude minus the source-run
χ magnitude. [MemoryLocal](LeanDarkMatterDerivation/MemoryLocal.lean)
proves the following strict bounds in native amplitude units.

| Reading at O | Lower bound | Upper bound |
|---|---:|---:|
| Gap at 2 | 0.058 | 0.061 |
| Gap at 3 | 0.105 | 0.120 |
| Gap at 4 using the remainder K | 0.125 | 0.180 |
| Actual gap at 4 | 0.190 | 0.230 |

The carrier increment at O from layer 2 to 3 is exactly zero. Even the
remainder at 4 exceeds the gap at 3. The full gap at 4 is larger still.
The [outward preparation](LATER_DEPARTURE.md) remains a separate test
of low local loading. None of its readings enter this comparison.

## Signed regional check

[MemoryBoundary](LeanDarkMatterDerivation/MemoryBoundary.lean) applies
the existing normalized clock formula to both histories. The signed
regional sum is positive at 2 and larger at 3. On layer 4, writing c₄⁰
for the probe-only value, the input to the linear spatial estimator splits as

```text
(|c₄⁰| − |c₄|)/χref = (|c₄⁰| − |K|)/χref + (|K| − |c₄|)/χref.
```

[MemoryRegion](LeanDarkMatterDerivation/MemoryRegion.lean) proves that
each term separately gives a strictly positive signed sum. Internal bonds
cancel. R has outgoing weight 10 and the other boundary sites together
have 230. The proof charges the worst allowed loss on every other crossing,
including the exterior contribution. In units of 1/(10000 χref), before
the common positive estimator factor, the lower margins are
10(1350 − 36) + 230(−4 − 36) = 3940 and
10(500 − 3) + 230(−4 − 3) = 3360. These bounds give positivity at 4
without asserting growth from 3 to 4.

The bounds use exact integer numerators for the native polynomials
([WakeFields](LeanDarkMatterDerivation/WakeFields.lean),
[ReturnShare](LeanDarkMatterDerivation/ReturnShare.lean)) and Lean kernel
inequalities ([local](LeanDarkMatterDerivation/MemoryChecks.lean),
[exterior](LeanDarkMatterDerivation/ExteriorCheck.lean),
[return](LeanDarkMatterDerivation/MemoryCut.lean)). The cached integer
arguments use the existing `share_id` identity. Run `python verify.py`
with the pinned dependencies to build and audit the declarations.

## Scope

This proves a finite field response through the first rebound. The
substrate clock formula supplies a local readout. The region and layer
labels remain external diagnostics. Distributed sampling and the weak
static calibration on this transient background require separate
justification. A positive sum gives no excess over the actual regional
energy by itself. The proof establishes neither a matter-free region nor
a sustained gravitational acceleration, an asymptotic mass, or a halo.
No fixed-scale continuum limit or observational identification is claimed.
**REPRESENTATION AUDIT INCOMPLETE** for physical gravity.
