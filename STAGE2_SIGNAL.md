# Stage 2 · A finite three-dimensional dent

[Overview](README.md) · [Proof stages](STAGES.md) · [Field theorem](LeanDarkMatterDerivation/Signal.lean) · [Action, dependencies and hashes](FOUNDATIONS.md)

## Result and scope

The new construction gives a dent with a measurable spatial difference across a full 3 × 3 × 3 region. It survives two phase-marked intervals with small local Ψ readings and small incident bond energy. **The outer sites have the deeper dent.** The earlier planar result and the new field result do not establish a central excess of gravitating matter.

The formal result concerns field records at designated sites. The timing reference and the normalization come from Ψ in the same solution. Assigning the sites, synchronizing the records and having access to both native fields are assumptions. Transporting those records to one detector, measuring distances with a substrate ruler and calibrating an ordinary mass remain separate physical problems.

## Design review

The target is a finite existence proof. Require a compact preparation with no initial χ deformation, outward phase current, a matched control, three complete spatial bands, three separated records, bounds on residual load and an accounting of the signed forces. Use no damping, source deletion, imposed trajectory, field reset, extra equation, simulation or galaxy data. The magnitude of the signal may decrease as the required separation from residual loading increases. Absolute detectability is outside this claim.

The earlier [planar preparation](LATER_DEPARTURE.md) still carries leading Ψ on its outer planes. Theorem `planar_obstruction` in [Patch](LeanDarkMatterDerivation/Patch.lean) bounds that load below for sufficiently small positive launch amplitude. The new preparation changes only the two initial layers. It repeats the field-current and clearance tests. No stage assembles results from two incompatible histories.

## How the calculation works

1. **Prepare a symmetric initial disturbance.** Both initial χ layers have real component 19 throughout the infinite lattice. Ψ starts inside the box [−11,11]³. Inside that box its profile is the sum of three copies of the same axis function. The five axis classes are the distances 0 through 4 to the nearest multiple of eight. The profile is repeated only inside the box. The outer sites already carry some of the initial pattern.
2. **Choose the wave phases analytically.** Let E be supported on axis class 4. Let A be the C19 difference on one axis and C = 1 − 2A/361. Use the polynomials U₀ = 1, U₁ = X, Uₖ₊₁ = X Uₖ − Uₖ₋₁. On initial layers n = 0 and 1 the complex axis profile is 361⁶ [U₆₋ₙ(C) − i U₅₋ₙ(C)]E. A common positive amplitude t scales Ψ. The integer factor clears denominators. This choice deliberately moves the leading Ψ profile away from the central cube. No χ profile or desired contrast is specified.
3. **Include interactions across axes.** The sum of the three Ψ profiles has cross terms in its squared magnitude and in the reciprocal area interaction. [Patch](LeanDarkMatterDerivation/Patch.lean) proves the exact C19 operator on a pair of axes. The result is 20 times the center minus four times the sum on the four axial neighbors minus the four diagonal values. [SpatialRow](LeanDarkMatterDerivation/SpatialRow.lean) and [Lift](LeanDarkMatterDerivation/Lift.lean) recover the full quadratic source, including both Ψ quadratures. Dropping the mixed terms would change the answer.
4. **Pass to finite amplitude.** Use the previous exact change of variables Ψ = t p, χ = 19 + t² d in the transverse sector. No nonlinear term is discarded. [Columns](LeanDarkMatterDerivation/Columns.lean) contains exact integer coefficients of the weak-launch polynomials. Only the first two Ψ columns initialize the history. The other entries certify identities at t = 0 using the kernel. The χ entries encode −38 · 361ⁿ Re d in the pair basis. [Volume](LeanDarkMatterDerivation/Volume.lean) proves the identities on shrinking dependency regions. Continuity transfers the strict signs and separations to one positive t simultaneously across sites, readings and bounds. This argument uses no sampled nonlinear history.
5. **Check passage.** The local phase charge formed from layers 1 and 2 is positive. At layer 2 net outward phase flux at each of the 27 sites exceeds half its earlier charge. Charge at the reference site increases between the early and later pairs. The phase charge is a transport tag. These statements do not identify the transported excitation with baryonic mass or prove that a particular particle traveled between those sites.

## Three complete spatial bands

The proposed comparison uses χ magnitude relative to the unmarked control, normalized by the Ψ intensity of the same reference at (4,0,0) on layer 6. The layer numbers label the mathematical records. The two phase marks are checked independently by [Probe](LeanDarkMatterDerivation/Probe.lean). The first relative phase product of the complex reference amplitudes, conj(Ψ₆) Ψ₇, has positive imaginary part exceeding ten times the absolute real part. The second, conj(Ψ₆) Ψ₈, has positive imaginary part and real part below minus half that imaginary part. These distinguish two successive phase records without specifying an equal physical duration.

For the gravity library's magnitude convention Cᵢ = ‖χᵢ‖/19, [Record](LeanDarkMatterDerivation/Record.lean) gives the following dimensionless comparison in native conventions. The multiplier 10⁶ merely makes the intervals legible.

```text
sample(n,i) = 10⁶ · 361 · (C_control² − Cᵢ(n)²) / |Ψ_reference(6)|²
```

| Squared lattice radius | Coverage | Layer 6 | Layer 7 | Layer 8 |
|---|---|---:|---:|---:|
| 0 | Center | (80, 200) | (400, 550) | (2000, 2100) |
| 1 | All six face sites | (1580, 1900) | (6000, 6550) | (19000, 19800) |
| 2 | All twelve edge sites | (3080, 3600) | (11600, 12550) | (36000, 37500) |
| 3 | All eight corner sites | (4580, 5300) | (17200, 18550) | (53000, 55200) |

The bounds hold pointwise. Equal-weight means over a shell therefore inherit its interval. The proof does not assume isotropy between grid directions. Corner sites are sampling positions, with no corner bonds added to C19. The intervals in [Bands](LeanDarkMatterDerivation/Bands.lean) enclose calculated coefficients and enter only the proof of the diagnostic. The comparison does not convert lattice radii into physical distances.

## What keeps the signal changing?

Write Dₙ = 361 − ‖χₙ‖². At layers 6, 7 and 8 the proof bounds the two-layer Ψ load and both orientations of every incident area and spring bond. The last kinetic reading uses layer 9. For any chosen M > 0 one sufficiently weak launch works for all readings. The combined load is less than Dₙ/M and less than the initial phase charge divided by M. These are scaling statements in native units. They supply no conversion between charge and energy.

[Bend](LeanDarkMatterDerivation/Bend.lean) bounds the **change in the rate of deepening**, a different quantity from the total dent. Let L be the positive C19 difference and h = 1/19.

```text
Δ²D₇ = D₈ − 2D₇ + D₆
M |Δ²D₇ − 76 h² Re(L χ₇)| < Δ²D₇
```

Thus at M = 100 the projected spring contribution accounts for this second difference to within 1%. A weak spring can store very little energy and still exert the dominant force. This does not apportion the whole dent to the spring.

[Trace](LeanDarkMatterDerivation/Trace.lean) separately subtracts the accumulated signed area and spring accelerations from the inward projection 19 − Re χₙ. The remaining component is positive. Its difference from the time-weighted local Ψ loading on layers 1–3 is less than 1/M of that component. This controls a signed remainder, with no assertion that the local component dominates the whole signal. No terms were switched off. The exact zero-amplitude control stays at χ = 19 and Ψ = 0. Its reference intensity vanishes, so only the raw zero deficit is compared there.

## Consequence for the halo hypothesis

For any inner and outer sites in distinct bands, the inner sample is **smaller** at every reading. The theorem `wrong_sign` proves that subtracting an ordinary prediction which is at least as large inside as outside and dividing by a positive kernel still gives a negative contrast. This would fail the proposed positive central excess test. The actual displaced source could have a different ordinary profile. That profile must be derived before deciding the excess.

The witness certifies finite spatial extent and short persistence. It has no proof of spreading outward from an initially isolated source, no long-time stationary halo, and no exclusion of a passing or converging disturbance from the exterior loading. The next physical question is whether this configuration is still distinguishable from its prompt response after a longer interval, or whether a localized outgoing preparation gives a decreasing radial deficit after clearance. The operational interpretation and continuum limit remain open.
