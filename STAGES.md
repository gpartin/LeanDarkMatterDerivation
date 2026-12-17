# V1 derivation stages

[Overview](README.md) · [Governing equations and first lemma](FOUNDATIONS.md)

## Work backward from the claim

A lower value of χ at one site could be a passing disturbance. A persistent but spatially uniform change could shift every clock together. Even an ordinary compact source produces a response outside its own volume. The proof therefore needs three distinguishable facts, all about **one freely evolving history**.

1. The source creates the change and moves away.
2. A spatially extended change survives its departure.
3. The remaining contrast would make an observer infer an extended excess over the present visible source.

All steps marked **open** are proposed obligations. Theorem names attached to proved steps refer to the local Lean sources. The [import ledger](FOUNDATIONS.md#existing-proofs-and-their-limits) lists what is already available.

## Proof rules

- Use two committed initial layers and the exact v40.5 recurrence. No subsequent input, source deletion, externally moved matter, damping, field reset, held χ, runtime projection or change of action.
- Choose a prepared state for which the argument is tractable. Fix the source definition, clocks, sampling regions and inference procedure before looking at the sign of the residual. A parameter may be chosen to exhibit existence. It cannot specify the desired residual, lifetime, missing mass or radial shape.
- Work with identities, symmetry, induction, finite sums, analytic inequalities and exact arithmetic in Lean. A finite closed-form example is allowed. No simulated trajectories, replay certificates, numerical curve fits or galaxy datasets are proof inputs.
- The initial control is the same background without the launch, evolved freely. Calibration histories establish a reading rule only. A second history cannot supply a missing part of the witness.
- Use lattice sites and update indices to prove dynamics. An observer uses ratios of substrate readings. V1 compares finite regions at one resolution. It makes no continuum claim and assigns no metres or seconds to a cube or tick.

## 1. Matter passes and produces a dent

**Question.** Can a concentration carried by Ψ depress χ and then leave the affected region under the two native equations?

**1.1 · Proved for two preparations · Initial response.** On the gravity reference, `bath_step` checks the full χ row at the excited site against every complex direction. `bath_change` and `bath_dent` prove the norm result in [Foundations](FOUNDATIONS.md#first-calculation) including the transverse response. This is a one-step statement. The separate compact passage uses the uniform vacuum reference, whose free evolution is proved by `control_free`. Both of its initial χ layers are identical to the control everywhere.

**1.2 · Proved for a field current · Physical interpretation open.** Use the invariant transverse sector Ψ = p e₁, χ = c e₃. The proof of `native_step` tests arbitrary Ψ and χ variations, including directions outside the sector. `free` supplies all future layers on the infinite lattice. `massive_row` and `rest_mass` identify the nonzero linear Ψ restoring coefficient at χ = 19. The transport tag is an exact phase charge. With A = cp and the common factor 1/h omitted, the balance reads

```text
Qₙ(i) = Im(conj(pₙ(i)) pₙ₊₁(i))
Jₙ(i,d) = (2h²/361) w_d Im(conj(Aₙ(i+d)) Aₙ(i))
Qₙ₋₁(i) − Qₙ(i) = Σ_d Jₙ(i,d)
```

`balance` and `reverse_flux` prove local conservation and opposite endpoint signs even with live, nonuniform χ. For h = 1/19, O the origin and R its +x neighbor, the initial data are

| Field | O | R | Elsewhere |
|---|---|---|---|
| c₀, c₁ | 19 | 19 | 19 |
| p₁ | 1 | −i | 0 |
| p₀, bare | (312 − 4i)/361 | −312i/361 | 0 |

R is already excited at layer 1. It initially has zero phase charge. Exactly 4/361 moves from O to R with zero flux on all other bonds leaving O. At layer 2, p₂(O) = 0 and χ at O has component 19 − 409/6859 − 4i/6859. This proves charge transfer. It does not identify this charge with electric charge, transported rest mass or all the energy in the packet.

**1.3 · Immediate clearance fails for the original pulse family.** Track the independent onsite indicator Lₙ = |pₙ|² + |pₙ₊₁ − pₙ|²/h². The second term catches a node with nonzero motion. `two_site_passage` and `bare_rebound` show that the bare pulse comes back with |p₃(O)| > 49/50. For a second preparation `launch` changes p₀ only on the 17 other neighbors to −(2/361) lap(p₁) − B. Here B is the local argument `launchBias`, unrelated to the action normalization. It is chosen analytically to cancel p₃(O) via `return_formula`. No later layer is edited. `passage_creates_dent` gives L₂(O) = 0 and a strictly deeper dent at layer 3. This cancellation is deliberately prepared. The χ depression and the charge transfer also occur without it.

**Countercheck.** `occupied_shell` proves all 17 auxiliary neighbors then have |p₂| > 7. For any member of the launch family, let Eₙ be the local `Stage2.nativeEnergy` using layers n, n+1 and Lᵦ the directed area energy at O on layer 2. `energy_split` retains the spring, sixth-power well, kinetic terms and area bonds. `rebound_tradeoff` gives, for every real u ≥ 0,

```text
6859 u (1 − |p₃(O)|) ≤ 722 Lᵦ + 24 u².
```

This follows from the centered return equation and the nonnegativity of each weighted square (|A| − u)². The test values 107 and 143 enter only the inequality. `no_quiet_exit` proves that either |p₃(O)| > 1/4 or Lᵦ > E₁. For exact clearance `clearance_increases_energy` proves E₁ < 375 and E₂ ≥ Lᵦ > 678. The numbers are local readings in lattice units, with no claim of global energy creation or of a mass conversion. `interior` explains why clearing a whole neighborhood immediately is still harder. Two empty layers at a site and emptiness of all its neighbors on the first of those layers force zero Ψ there one layer earlier.

**1.4 · Later clearance proved for a weak field current · Physical interpretation open.** [Memory after departure](LATER_DEPARTURE.md) gives the construction, the two force contributions and the audit boundary. It uses a wider compact initial preparation. The original two-site launch is a separate result.

Theorem `Dent.Late.memory_after_departure` compares one freely evolved history across a 5-by-5 central patch with increased phase charge on two outer patches. At layers 4 and 5 the local Ψ load and all incident bond energies can be arbitrarily small relative to the χ squared-norm deficit in native units, with amplitude depending on the requested separation. The original local Ψ forcing accounts for the remaining signed local component to arbitrarily small relative error. Most of the full inward projection comes from past and current bond forces. The theorem addresses a prepared current. It does not prove departure of a self-bound particle or sustained clearance.

**Deliverables.** [The earlier obstruction](LeanDarkMatterDerivation.lean) and [the later existence result](LeanDarkMatterDerivation/Origin.lean) both hold. The later result covers a field-level version of Stage 1. The next unresolved physical comparison must account for how the displaced excitation and the changing χ gradients affect observer readings. Do not infer an unexplained mass from the local diagnostic.

## 2. A measurable, extended dent survives

**Question.** Can a nonuniform dent survive clearance for long enough to distinguish it from a passing signal?

[Stage 2 analysis](STAGE2_SIGNAL.md) details the new initial data, coefficient identities, bounds and assumptions. The earlier planar launch leaves a loaded outer plane by `planar_obstruction`. The three-axis launch repeats Stage 1 on the very history used here. Theorem `extended_dent_after_passage` includes positive phase charge, net outward flux and a subsequent deficit at every sampled site. Theorem `unmarked_control` gives zero raw deficit at every site and time without the launch.

**2.1 · Proved over the finite interval.** The signed recurrence from [Ledger](LeanDarkMatterDerivation/Ledger.lean) retains the full force. Theorem `survives` bounds the positive local component after subtracting accumulated area and spring forces at layers 6, 7 and 8. The local loading on layers 1–3 explains that component to arbitrarily small relative error for sufficiently weak launches. Theorem `mostly_spring` separately identifies the spring contribution to the second difference of the full squared-magnitude deficit. The amplitude can depend on the requested error.

**2.2 · Proved on three full bands and the center.** Theorems `radial` and `spatial` cover all six face positions, twelve edge positions and eight corners around the center with strict pointwise bounds. These are sampling positions on the C19 lattice. Every outer band is deeper than every inner band at each reading.

**2.3 · Partial · Establish usable persistence.** Theorems `phase_window` and `temporal` give two distinct phase marks after the reference reading and a growing deficit at every sampled site. Clearance uses both Ψ layers and both directions of the incident bonds. A remote disturbance could still be crossing the region. Bound the prompt response from the exterior loading over a measurement interval, or construct a localized outgoing preparation that passes the same tests after its front has passed. Show how an internal observer can collect and synchronize the readings in that interval. The existing reference assumes access to simultaneous records.

**2.4 · Localized launch tested · Central contrast passes, clearance fails.** The [single-site launch](POINT_LAUNCH.md) starts with Ψ at O only and uniform χ on both layers. Theorems `cone` and `edge_front` prove motion of the leading edge for all distances. Theorem `point_launch` proves outward current, positive phase charge at the first and second shells and a strict central maximum at layers 3 and 4 for sufficiently weak launches. At both readings over 98% of the original phase charge remains at O. Theorem `finite_horizon` shows that decreasing amplitude alone cannot separate the load arbitrarily far from the dent in any fixed finite window. The bound may deteriorate with time.

**Remaining test for 2.3.** Construct a localized finite-width outgoing packet. Check the two-layer load, surrounding bond energies and accumulated forces together with the spatial sign on that one history. The leading front leaving the patch is insufficient.

**Stage boundary.** [Signal](LeanDarkMatterDerivation/Signal.lean) establishes finite field persistence. It does not establish outward spreading from an isolated body or an internally measured halo. Theorem `wrong_sign` rules out a positive excess for the Stage 2 samples under a nonincreasing ordinary comparison and a positive calibration. Stage 3 must independently derive the comparison for the displaced excitation.

## 3. An observer infers an extended excess

**Question.** Would the remaining signal be interpreted as additional gravitating matter using the same calibration as ordinary matter?

**3.1 · Open · Derive the observable.** Theorems `reading_sq` and `local_contrast` establish two reduced magnitude readings at O below control, the later one lower. These are field diagnostics. Start with the gravity library's normalized magnitude clock, `C = ‖χ‖ / 19`. Its definition is available. Its interpretation as a running clock on this new history requires proof. Construct a substrate clock or phase comparison and show how its readings recover the contrast, including errors from the varying background. Use native timing or ruler ratios to identify the bands. Fix a reference clock and synchronization protocol. Compare each reading to its matched ordinary background. A raw array of χ values or counted site separations alone gives only a field diagnostic.

**3.2 · Open · Calibrate without assuming gravity for the wake.** For ordinary comparison sources, derive the response of the same observable using the gravity library, with a positive, independently measured source strength. Prefer the finite C19 kernel. The existing inverse-distance theorem is a first-order far-field limit for specified sources. Do not apply it directly to a changing dent. Prove a positive calibration and control the finite-amplitude, finite-distance and timing errors, or restrict the entire claim explicitly to a first-order comparison. Count the present visible source, including the departed packet wherever it now lies. Bound its response, delays, and any remaining material loading. Do not define visible mass by inverting the same clock signal.

**3.3 · Open · Prove the excess has spatial structure.** One proposed sufficient witness uses three ordered bands. Let `d₁,d₂,d₃` be the observed fractional clock deficits and `b₁,b₂,b₃` the independently predicted ordinary-source deficits. For adjacent pairs define

```text
Xᵢⱼ = [(dᵢ − dⱼ) − (bᵢ − bⱼ)] / Kᵢⱼ
```

Here `Kᵢⱼ > 0` is the ordinary clock contrast per unit source strength for that pair, obtained independently in 3.2. It cannot be fitted to the wake. Let `Eᵢⱼ ≥ 0` bound all errors in these same inferred units, including calibration uncertainty. A sufficient certificate at both readings is

```text
X₁₂ − E₁₂ > 0
X₂₃ − E₂₃ > X₁₂ + E₁₂.
```

The first inequality establishes excess. The second excludes merely increasing the strength of the same compact calibrator, which would give equal normalized excesses. First prove that ordinary control property for the chosen calibration. This is a finite diagnostic of an extended apparent source. It does not uniquely determine a density or establish a force on a star. An equivalent independent contrast test is acceptable if it excludes the same alternatives without imposing the answer.

**Deliverable:** `clock_infers_extended_excess` supplies positive lower bounds for the same cleared region at the declared readings. A χ residual alone passes only Stage 2. A single equivalent compact mass passes only the excess part of Stage 3.

## Final theorem · Open

Proposed statement in words, `v405_admits_halo_like_clock_excess`:

> There exist admissible initial layers, a freely evolving v40.5 history, a matched reference and a finite substrate measurement protocol such that a localized matter excess produces a χ dent, leaves the region, and an extended clock contrast remains during a subsequent measurement. Under a separately established ordinary-source calibration, the observer infers a positive spatially extended excess beyond the contribution of the visible matter.

The final Lean statement must exhibit the data and prove the three conclusions. It cannot accept a persistent dent, an effective halo, or any of the sign inequalities as hypotheses. The reference, clocks, units, packet and observation interval must agree across all stages. If only a tangent result is proved, name it as such. To assert a nonzero finite-amplitude example, transfer strict inequalities by a proved remainder bound or continuity argument.

## Review before claiming V1

Check the no-launch result, the ordinary-source comparison, and the bookkeeping for energy left in the fields. Check that the clock convention was fixed in advance. Confirm that no imposed time series, initial halo, fitted memory kernel or assumed inverse-distance force appears in the proof. Build the declared Lean modules and inspect all production declarations for placeholders and nonstandard axioms. Preserve partial lemmas if a construction fails. A failed preparation rejects that example alone.
