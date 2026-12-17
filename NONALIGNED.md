# Nonaligned transport and response

## Preflight

Finish line for the full claim is an unforced moving source that sustains a χ deficit and produces a net inward material response attributable to the deficit. Work in the [v40.5 lock and equations](FOUNDATIONS.md), with no simulation. Reuse the pinned C19Core action and its unrestricted variations, the gravity clock, and the local transport and boundary theorems before introducing any local lemma. Keep dependencies downstream of these libraries. No changes to the governing equations or LeanPool.

1. Prove an exact nonaligned current-bearing solution in an infinite periodic sheet geometry. Check both native forces, a nonzero phase current, a depressed χ magnitude and its replenishment term for every update. Distinguish throughflow from net deposition, and ongoing loading from a claim that current alone causes the depression.
2. Use the spare component of Ψ for a material probe. Derive its update and reaction on χ from the same action against arbitrary variations. No added field, held source, fitted law, omitted outflow or post-step correction.
3. Start equal probe samples on opposite sides of one interface with zero cross-current. Compare the signed transfer with a symmetric control. Count both exterior flanks and check continuity. Distinguish lattice diagnostics and measurable field ratios from a distance or gravitational force inferred by an inhabitant.
4. A short inward response is a diagnostic. A gravitational interpretation additionally requires a material motion comparison that isolates an excess over the ordinary source, persistence and a scale-controlled limit. Preserve exact cancellation whenever the full boundary condition of the existing theorem applies. A repeating slab cannot establish a localized halo.

## What survives the checks

The [combined theorem](LeanDarkMatterDerivation/SheetAudit.lean) is `Dent.Sheets.local_shift_with_cancellation`. It combines the [exact witness](LeanDarkMatterDerivation/SheetResult.lean) with a check against V1. The material signal crosses toward the loaded sheet. Applying V1's static clock estimator across a complete period at launch gives **zero**. These statements measure different things. One compares transported probe charge on the two sides of an interface. The other sums signed estimates of the source inferred from clock readings.

### 1. Current and replenishment

[Geometry](LeanDarkMatterDerivation/SheetGeometry.lean), [balance](LeanDarkMatterDerivation/SheetBalance.lean) and [throughflow](LeanDarkMatterDerivation/Through.lean) import the local transverse V1 sector, C19Core's free-equation predicate and its centered phase law. Use the exact time increment h = 1/19. The infinite lattice repeats along x. The carrier occupies Ψ component 0 on even planes, with spatial factor i^(x+y) there and zero on odd planes. χ occupies component 2, with positive level a on loaded planes and b in the gaps. The carrier has squared amplitude m. Its area has C19 eigenvalue 20. Contributions on opposite sides of an empty plane cancel, while the phase current on the loaded plane is nonzero along the negative y direction.

```text
F(x) = −3(x²−361)⁵/19⁸
F(b)b = 24(b−a)
(401/361)ma = F(a)a + 24(b−a)
centered frequency parameter = (401/361)a² + m
```

Choose b = 16 as initial data. The balances determine a ≈ 14.49704 and m ≈ 14.65587. The harmonic time factor obeys the exact centered recurrence. In `maintained`, the matter loading cancels the strictly positive radial well and spring recovery on the loaded plane at every layer. No field is held fixed by the algorithm. This establishes continuing support with a through-current. It gives neither net accumulation of matter nor a proof that motion is essential to the support.

### 2. Material probe on that same solution

[Duo](LeanDarkMatterDerivation/Duo.lean) uses the remaining Ψ component for a probe, including its backreaction. `coupled_step` checks the restriction against arbitrary native variations using the pinned action slope and incident-bond theorem. `tracer_balance` reuses the V1 phase-charge continuity identity. [Initial data](LeanDarkMatterDerivation/Interface.lean) place the probe only on x = 0 and 1 with equal amplitudes −it and t at layers 0 and 1, respectively. Here t is probe amplitude. Each interface starts with zero probe current. All sums are per transverse lattice site.

[Continuity](LeanDarkMatterDerivation/Persistence.lean) and [finite_hold](LeanDarkMatterDerivation/Hold.lean) give a precise persistence statement. For any finite N, every sufficiently small positive t preserves a nonzero carrier current at the reference bond, a lower χ magnitude at the loaded site than across the gap, and a positive restoring drive with absolute net radial response less than half that drive through N. This does not provide a single nonzero t good for all N.

### 3. Direction and control

[SheetClock](LeanDarkMatterDerivation/SheetClock.lean) reconstructs the difference in squared normalized gravity clocks from local in-phase ratios of two probe samples and the carrier intensities. For the prepared pair this meter equals (b²−a²)/361. [threshold](LeanDarkMatterDerivation/SheetResult.lean) in namespace `Dent.Sheets` gives the exact criterion for 0 < t ≤ 1.

```text
inward transfer across the cut  ⇔  385 × meter > m
                                 ⇔  (385/361)(b²−a²) > m
```

The clock contribution is about 48.88312 and the opposing local intensity is about 14.65587. The difference is positive. The meter uses substrate fields. A distributed synchronization protocol and measurement of physical distance have not been derived.

[Transfer](LeanDarkMatterDerivation/Transfer.lean), [Inward](LeanDarkMatterDerivation/Inward.lean), [Net](LeanDarkMatterDerivation/Net.lean) and [MeasuredShift](LeanDarkMatterDerivation/MeasuredShift.lean) include every crossing bond and both exterior flanks. On layers (2,3) all four populated plane charges are positive, all others vanish, the total remains 2t², and the loaded half gains charge. For sufficiently weak nonzero probes the normalized centroid moves inward by between 0.001 and 0.0011 plane spacings. This is a lattice diagnostic of the first response. No extrapolation to sustained acceleration is justified.

[FlatTest](LeanDarkMatterDerivation/FlatTest.lean) changes only the two initial χ layers to uniform b. Both histories evolve freely. `new_dent` proves that χ drops at x = 0 and rises at x = 1 on the next layer, even for t = 0. The first nonzero probe current in this control flows outward. The control creates a dent, but the proof does not show that it evolves into the maintained profile. Its initial energy differs from that of the periodic profile.

### 4. What this excludes and what to reuse next

`paired` applies [V1 decode](LeanDarkMatterDerivation/Decoder.lean) to the same launch clocks and proves equal and opposite estimates for one loaded plane and its gap. The calibration of that estimator for weak decaying sources in LeanGravityDerivation does not automatically extend to periodic sheets. The [earlier 9–10% excess](V2_STAGES.md) used a different, aligned preparation. It cannot be attached to the present probe.

To test an extra gravitational contribution, reuse the [V2 boundary identity](LeanDarkMatterDerivation/Boundary.lean), the native energy accounting with both Ψ components, and the probe continuity theorem on one localized history. Count the compensating region and use a control matched for ordinary source energy. Demonstrate a persistent excess response outside the loaded region. Establish a substrate-based distance and a fixed-physical-scale limit before interpreting it as a continuum force. No halo, extra asymptotic mass or universal attraction follows from this sheet.

Run `python verify.py` at the repository root. The build and compiled declaration audit include all modules and the combined theorem. The [authority record](FOUNDATIONS.md) contains the two unchanged equations, hashes and dependency pins.
