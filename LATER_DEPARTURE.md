# A later dent with small incident bond energy

[Overview](README.md) · [Stages](STAGES.md) · [Locked equations](FOUNDATIONS.md)

## What the existence theorem asks

Use the transverse sector of the unmodified v40.5 action. At two later readings require the χ norm to stay below its undisturbed value, the local two-layer Ψ indicator and incident bond energy to be small, and an inward contribution to remain after accounting for every signed bond force since launch. Require these facts simultaneously on a connected patch. An outward phase current and increased charge farther out check motion independently.

There are three different questions here.

| Question | Lean result |
|---|---|
| Must a later χ dent be accompanied by comparably large current bond energy? | No. The ratio of current incident energy to the squared-norm deficit can be made arbitrarily small in lattice units. |
| Is there a positive local contribution after subtracting the accumulated forces from the bonds? | Yes. It is small in this example. It comes predominantly from the local Ψ loading on the first two active layers. |
| Would the same dent form without the bonds, or would a freely running observer infer extra matter? | Neither follows. The bonds strongly influence this history. No force is turned off in the proof. |

## Construction and checks

**Design review.** This is a new compact, weak launch. It is separate from both the earlier two-site launch and the rotating gravity reference. The earlier rebound bound still applies to its own family. A single initial preparation must pass all checks on one history. Both χ layers start at 19 everywhere. No initial dent, subsequent field edits, source deletion, held background, damping, projection, model change, trajectory replay or galaxy data are permitted. The result is a discrete field diagnostic.

**1. Prepare two layers.** Use h = 1/19 and the box with each coordinate between −9 and 9. Outside it Ψ is zero on both initial layers. Inside it take a planar profile indexed by x modulo four. Its three entries are the values on classes 0, ±1 and 2. This symmetry is used only inside the relevant domain of dependence. The lattice is infinite. No periodic boundary feeds the patch.

For a triple f the full C19 difference L has rows 12(f₀−f₁), 6(2f₁−f₀−f₂) and 12(f₂−f₁). Each side along x has weight six, including transverse edge neighbors. Set C = 1 − 2L/361, where 1 means the identity, and let E = (0,0,1). The two initial Ψ profiles, multiplied by a real positive amplitude t, are

```text
p₁ = (C³−2C)E − i(C²−1)E
p₂ = (C²−1)E − iCE
p₀ = C p₁ − p₂
```

Only p₀ and p₁ initialize the history. The linear mode polynomials are deliberately phased to focus the leading Ψ coefficient away from the center at layers 4 and 5. The outer patches are populated from the beginning. We do not assert that a single isolated particle crossed two cubes, or that arbitrary matter behaves this way.

**2. Keep the nonlinear dynamics.** [Scale](LeanDarkMatterDerivation/Scale.lean) writes the transverse components as Ψ = t p and χ = 19 + t² d. The real amplitude t is independent of the layer number. The theorem `commute` proves exact agreement with the native step for all t, including both reciprocal area terms, the live χ spring, and the full fifth-power restoring force. In particular

```text
|χ|² − 361 = t² (38 Re d + t² |d|²).
```

The rescaled equations are regular at t = 0. The first nontrivial χ coefficient then obeys the operator D = 1+C with source −conj(p)(2p−Cp)/19. [Planes](LeanDarkMatterDerivation/Planes.lean) and [Jet](LeanDarkMatterDerivation/Jet.lean) prove the reduction on the finite dependency region. [Coefficients](LeanDarkMatterDerivation/Coefficients.lean) checks exact rational polynomial identities on the three spatial modes. For the displacement from an applied source the first four response polynomials are 1, D, D²−1 and D³−2D. These are coefficient identities, with no finite-amplitude fields supplied as evidence. Continuity transfers strict inequalities to the exact coupled histories for sufficiently small nonzero t.

**3. Verify motion and the two readings.** [Transport](LeanDarkMatterDerivation/Transport.lean) proves positive Ψ phase charge on layers 1–2 and net outgoing flux at layer 2 greater than half that charge at each central site. Charge on each outer patch increases between the early and late pairs. The patches are x = 0 and x = ±2, with y and z between −2 and 2. [Departure](LeanDarkMatterDerivation/Departure.lean) proves the squared-norm deficit is positive at layers 2 and 4 and strictly greater at layer 5 than at 4. This does not imply monotonic deepening at every intervening layer.

The measurements at n = 4,5 use Ψ on n and n+1, including 6. [Budget](LeanDarkMatterDerivation/Budget.lean) counts both orientations of all 18 incident bonds at each site, including the full χ spring. For each fixed M > 0 the proof obtains the following strict inequalities at both readings, with one t for all sites.

```text
Tₙ = |Ψₙ|² + |Ψₙ₊₁−Ψₙ|²/h² + incident bond energy at n
M Tₙ < 361 − |χₙ|²
M Tₙ < Q₁
M Tₙ < Rₙ
```

These are asymptotic comparisons of native numerical quantities with different meanings. They supply no mass or energy conversion. The leading Ψ coefficient vanishes locally at 4, 5 and 6 and at immediate neighbors at 4 and 5. The χ differences scale as t², so their spring **energy** scales as t⁴ while the spring **force** can still scale as t². No bound on the entire remote packet or on later returns follows from this local estimate.

**4. Separate the forces.** [Ledger](LeanDarkMatterDerivation/Ledger.lean) projects the exact centered recurrence onto the initial χ direction. Let Fᵦ be the real component of the two bond accelerations in the χ equation, positive outward. Then

```text
Pₙ = 19 − Re χₙ
Rₙ = Pₙ + h² Σⱼ₌₁…ₙ₋₁ (n−j) Fᵦ(j)
   = h² Σⱼ₌₁…ₙ₋₁ (n−j) [|Ψⱼ|² + 3(|χⱼ|²−361)⁵/19⁸] Re χⱼ.
```

[Share](LeanDarkMatterDerivation/Share.lean) bounds this signed decomposition of the inward projection. These are neither energy fractions nor fractions of the norm deficit.

| Layer | Local contribution Rₙ/Pₙ | Combined contribution from the two bond forces |
|---|---|---|
| 4 | Strictly between 3% and 4% | Between 96% and 97% |
| 5 | Strictly between 0.8% and 0.9% | Between 99.1% and 99.2% |

[Origin](LeanDarkMatterDerivation/Origin.lean) isolates the original local loading Aₙ = h² Σⱼ₌₁…₂ (n−j)|Ψⱼ|² Re χⱼ. For the same launch, M |Rₙ−Aₙ| < Rₙ. For example, M = 100 bounds the net difference by 1% of the local contribution. This controls the combined signed remainder from the well and later local loading. It is not a bound on their separate absolute values.

**Quantifiers matter.** The theorem `Dent.Late.memory_after_departure` chooses a positive amplitude below 1/M for each M. Weakening the pulse also weakens the dent. It gives no fixed minimum observable signal and no assertion that one fixed launch works for all tolerances. The force accounting uses the same coupled fields throughout. It cannot establish causal independence by removing a term and reusing the same history.

## Remaining boundary

The native state stores only Ψ and χ with their previous layers. The field result uses external lattice labels. It proves a prepared field-current example over a patch and two adjacent readings. An internal observer still needs a calibrated substrate clock and ruler, a spatially extended signal lasting a measurement, and an ordinary-source comparison including the displaced matter. No continuum halo, gravitational mass excess, physical dark matter or astronomical fit is inferred here.
