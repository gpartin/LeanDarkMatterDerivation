# Foundations for the dark-matter existence argument

[Overview](README.md) · [Stages](STAGES.md)

## Fixed starting point

Use Paper 45 v40.5, the FlatV37 / V3.7 directed area-plus-spring action. Work in lattice units. At each site Ψ and χ are both complex three-vectors. The two native fields and their preceding layer determine the next layer. The formulas below record the conventions for review. The Lean development imports the pinned Core definitions.

```text
χ₀ = 19, B = 1, κ = 19
wₙ = 2 on the six faces, 1 on the twelve edges
ρΨᵢ = Ψᵢ†Ψᵢ,  ρχᵢ = χᵢ†χᵢ,  Sᵢ = ρΨᵢ + ρχᵢ
Wᵢ = χᵢ × Ψᵢ
Gᵢ = Σₙ wₙ (Wᵢ − Wᵢ₊ₙ)
Hᵢ = Σₙ wₙ (χᵢ − χᵢ₊ₙ)

L = T − U
T = ½ Σᵢ (‖∂ₜΨᵢ‖² + ‖∂ₜχᵢ‖²)
U = Σᵢ [(ρχᵢ − 19²)⁶/(4·19⁸) + ½ ρχᵢρΨᵢ + ¼ ρΨᵢ²]
  + Σᵢ Σₙ wₙ [‖Wᵢ₊ₙ − Wᵢ‖²/(2·19²) + ½ ‖χᵢ₊ₙ − χᵢ‖²]

∂²Ψᵢ/∂t² = −Sᵢ Ψᵢ − (2/19²) (Gᵢ × conj(χᵢ))
∂²χᵢ/∂t² = −[ρΨᵢ + 3(ρχᵢ − 19²)⁵/19⁸] χᵢ
            − (2/19²) (conj(Ψᵢ) × Gᵢ) − 2 Hᵢ

qᵢⁿ⁺¹ = 2qᵢⁿ − qᵢⁿ⁻¹ + h² aᵢ(qⁿ),  q = (Ψ, χ)
```

Both bond orientations are included. The cross product is bilinear, with conjugation shown explicitly. Both accelerations use the same committed layer. On the infinite lattice use the local incident variation and relative observables. Do not sum an infinite uniform background as if it had finite energy. The spring transfers deformation. No friction term is present. An exactly conserved continuous-time Hamiltonian would not by itself prove that a two-layer numerical energy reading is exactly conserved.

## Existing proofs and their limits

Use Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with the shared C19 workspace. Depend directly on the two owner repositories. No LeanPool dependency is needed.

| Pinned source | What is available | Limit on reuse |
| --- | --- | --- |
| [C19Core](https://github.com/gpartin/C19Core/tree/256162ba4119650411258c4776638458ad21a481) | `LeanDirac.substrate_action_variation`, `LeanEinstein.Stage1.equations_of_motion`, `LeanGauge.advance_reverse` and `advance_unique` | The finite update is reversible. Spatial spreading can still reduce a local dent. |
| [Core incident variation](https://github.com/gpartin/C19Core/blob/256162ba4119650411258c4776638458ad21a481/C19Core/Extensions/Incident.lean) | `LeanEinstein.Stage1.incident_is_native` and the infinite-lattice predicate `FreelyEvolves` | The local theorem `free` supplies this predicate for every initial pair in the transverse sector. |
| [Gravity reference family](https://github.com/gpartin/LeanGravityDerivation/blob/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d/LeanGravityDerivation/Stage2/PopulatedFamily.lean) | `body_histories`, `measured_body`, independent energy and clock variations | The rotating family has a fixed radial profile. Its Ψ population maintains the profile. It is a control, not evidence of a wake after departure. |
| [Gravity source audit](https://github.com/gpartin/LeanGravityDerivation/blob/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d/LeanGravityDerivation/Stage2/SourceAudit.lean) | `energy_allocation`, `clock_from_measured_energy` | The Green response concerns a derivative at zero on a bounded decaying family with compact support of the measured energy variation. It is not a general instantaneous inverse for moving matter. |
| [Gravity solid ball](https://github.com/gpartin/LeanGravityDerivation/blob/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d/LeanGravityDerivation/Stage2/SolidBallClock.lean) | `massive_ball_clock` connects the measured first-order energy, clock and inverse-distance far field | No orbital law or extra source follows just from a lower clock reading. |

The pinned [framework record](https://github.com/gpartin/C19Core/blob/256162ba4119650411258c4776638458ad21a481/FRAMEWORK.md) carries the authority digests. Local SHA-256 values at planning time follow.

```text
57b5efb0c7a2121d3c7c0f8bdf1db5f8d5d82b0e47b166c90dded42c4a61cb33  docs/LFM_CURRENT_FRAMEWORK_V40_5.md
aa0c54a4adb7a4cc34732a7f4ed6f0c84dc24c1792cdfc629b66cb1da963bc76  docs/framework_lock_v40_5.json
```

## First calculation

**Verified in [Bath.lean](LeanDarkMatterDerivation/Bath.lean).** Use the zero-profile [gravity background](https://github.com/gpartin/LeanGravityDerivation/blob/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d/LeanGravityDerivation/Stage2.lean). It has radius `R = 7565233/500000`, time step `h = 1/19`, and nonzero Ψ density `bath`. The vacuum radius 19 is a parameter in the equations, not the radius of this prepared background.

At a chosen site let the current unperturbed fields be `χ = c e₃` and `Ψ = p e₃` using ordinary one-based axes. Then `|c| = R`, `|p|² = bath`. The next unperturbed χ is `z c e₃` with `|z| = 1` and `Re z = 1 − h² K/2`, where K is the gravity reference's squared recurrence frequency. Change the current Ψ at this site to `p e₃ + a e₁`. Keep χ on both initial layers unchanged and leave all neighbors on the reference. Use the previous Ψ layer of the reference for this first lemma.

Only the chosen site has a nonzero oriented area at this layer. Hence `G = 24 W` there and the initial χ spring difference is zero. Expanding the χ force gives

```text
β = 48/361,  λ = 1 + β
χ_next = c [(z − h² λ |a|²) e₃ + h² β conj(p) a e₁]

(‖χ_next‖² − R²)/R²
  = −h² |a|² [2 λ Re z − h² (β² bath + λ² |a|²)].
```

The transverse term contributes to the norm and must be kept. Theorem `bath_step` checks the proposed next vector against all χ variations of the incident potential at that site. The rational bounds `0 < bath < 63` and `0 < K < 56` then give the following estimate for `0 ≤ |a|² ≤ 1`.

```text
bracket ≥ 2 λ (1 − 56/722) − (63 β² + λ²)/361 > 2
```

Thus the first-step change in squared norm is negative for a nonzero perturbation in that interval. Theorem `bath_change` gives the identity including exact cancellation at zero, `margin_gt` the estimate and `bath_dent` the strict decrease. These are local χ results conditional on the stated initial magnitudes.

This calculation tests dent creation only. The initial packet for the full theorem must additionally pass the transport and clearance tests. In particular the spatial area term is active for this perturbation even though it vanishes for the aligned background.

## Analytic route to persistence

Let `xₙ = χₙ − χₙ(control)` at any site, `Fₙ` the corresponding full acceleration difference, and `m` the clearance layer. Telescope the two-layer recurrence. For every integer `k ≥ 1` the identity is

```text
xₘ₊ₖ = xₘ + k(xₘ − xₘ₋₁) + h² Σⱼ₌₀…ₖ₋₁ (k − j) Fₘ₊ⱼ.
```

Theorem `accumulated` in [Memory.lean](LeanDarkMatterDerivation/Memory.lean) proves this by induction in the transverse sector. Its argument m denotes the preceding layer, so the formula here starts at Lean index m + 1. Theorem `memory_bound` gives the weighted sum estimate. Bound the weighted force sum over the relevant C19 neighborhoods from admissible field data and the coupled equations. The bound itself cannot be an unexplained hypothesis. A useful first estimate for the summed contribution is `h² k(k+1) B_F/2` when a uniform bound `‖F‖ ≤ B_F` has been proved. If cancellation matters, retain the signed projection on the rotating reference before estimating norms. Use

```text
‖χₙ‖² − ‖χₙ(control)‖² = 2 Re ⟨χₙ(control), xₙ⟩ + ‖xₙ‖²
```

to distinguish a genuine amplitude dent from a phase change. Compare the margin at clearance to the largest allowed change over the actual reading interval. The recurrence identity supplies no lifetime without this inequality.

Near vacuum the local well force vanishes to fifth order in the density displacement. The neighbor spring is linear in vector differences, and the rotating reference is away from vacuum. Neither slow recovery nor a positive halo signal follows from the power of the well alone.
