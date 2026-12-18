# A residual central depression and three inward wavefront readings

**V405-DM-LENSING-CENTER-20261218 · Paper 45 v40.5 · Local Lean result**

[The combined theorem](CenterDelays.lean) is `DentOptics.Delay.Center.centralDelays`. One compact three-axis Ψ preparation starts with χ uniform and at rest. The free equations create a depression whose central axial deficit exceeds that of each of its 26 neighbours on layers 35, 36 and 37. Separate transverse probes arrive at that site on those layers. All three accumulated link readings and all three final increments point inward. At the crossing the contribution from the axial deficit exceeds the absolute value of the direct material term.

| Offset along each diagonal coordinate | Arrival layer | Centre vs all 26 neighbours | Accumulated link | Last increment | Local χ term vs direct Ψ term |
|---:|---:|---|---|---|---|
| 34 | 35 | Deeper | Inward | Inward | Larger in magnitude |
| 35 | 36 | Deeper | Inward | Inward | Larger in magnitude |
| 36 | 37 | Deeper | Inward | Inward | Larger in magnitude |

## Question and controls

The [earlier delay test](DELAYS.md) found a deeper rim and outward final increments at 6, 7 and 8. Its accumulated sign even switched. We kept its optical observable, field equations, step and transverse launch convention. We changed the initial material profile, support and delays. Those changes prevent attributing differences in the total readings to a single variable. The [two-pulse wake](SUBSEQUENT.md) concerns a different setup in which a preceding pulse is present.

Before accepting this example we required a flat axial start on both committed layers, compact material support, outward transfer, low local load, a strict central maximum of the deficit and positive signs for the actual probe. No prescribed χ profile, held source, reset, external bend, simulated trajectory or change to the force law enters the argument. No universal sign is assumed.

## From initial fields to the readings

1. **Preparation.** [CenterLift](CenterLift.lean) specifies Ψ on layers 0 and 1 in the coordinate box of radius 40 and zero Ψ outside. In the unilluminated history χ is axial with value 19 on both layers everywhere. The illuminated trials add the same compact transverse carrier samples as [Flight](DentFlight.lean), displaced diagonally by the stated offsets. The central axial start is unchanged.
2. **Construction.** [CenterRows](CenterRows.lean) gives exact integer polynomial certificates. The folded axis classes run from 0 to 4 by distance to a multiple of 8. Write Eⱼ for the class indicators. The design chooses the leading Ψ columns at layers 35 and 36 proportional to 4 E₃ − 4 E₄ and 2 E₃ − 6 E₄ + i E₃ respectively, with common factor 361³⁵, summed over the three coordinates. The reversible linear coefficient recurrence supplies the two starting columns. All χ corrections start at zero. Only the starting data are used to define the free nonlinear solution. The elaborator produces one table. `checkedSteps` verifies all 36 consecutive triples in the kernel. `certifiedHistory` uses two-step induction and the V1 pair and axis lift to prove agreement through layer 37 on boxes of radius min(40, 41 − n). The optical readout at n uses `dataAt (n + 1)` from that same table. Only the leading coefficients have these simple zeros.
3. **Departure.** [CenterTransfer](CenterTransfer.lean) uses the exact local phase-charge balance. At each of the 27 sites the charge for the pair 28–29 is positive. The net outward flux at 29 exceeds half that charge. [CenterDepth](CenterDepth.lean) and [CenterWindow](CenterWindow.lean) prove positive, strictly increasing axial deficits from 34 through 37 and a strictly deeper centre on 35 through 37. Thus the dent is still deepening. The result does not measure the time until recovery.
4. **Clearance.** For any positive comparison factor M one sufficiently small positive material amplitude works for the entire window. On each incoming pair m, m+1 the local Ψ load (squared amplitude plus squared backward velocity) times M is below the preceding deficit. This also holds on the actual illuminated screen by first-contact agreement. No exact absence of matter or vanishing bond energy is assumed. M is a native-unit comparison, with no lower bound on absolute signal strength.
5. **Signs.** [CenterOptics](CenterOptics.lean) and [CenterRead](CenterRead.lean) sum the exact first-contact contributions along the incoming ray. The scaled signs at zero amplitude are strict integer inequalities. Continuity transfers them to the same nonzero amplitude as the departure and depth results. The optical band contains sufficiently small positive wave numbers. Lean checks the free histories, forward arrival, untouched earlier screen, axial agreement at contact and both inward readings.
6. **Local attribution.** [CenterContrast](CenterContrast.lean) isolates the two terms in the last increment of that same ray. The inner site is the origin and the outer site is (1,0,0). With D = 361 − |χ[2]|², A = (2/361)ᵐ, and J inward positive, the unmodified link law gives

```text
P = |Ψouter[0]|² − |Ψinner[0]|²
C = 3 [(A² − Douter)⁵ − (A² − Dinner)⁵] / 19⁸
Jₘ − (2/361)² Jₘ₋₁ = (1/19)² A² (P + C)
C > |P|
```

Here Jₘ₋₁ is the upstream reading on the same ray. The bound compares the direct local Ψ term with the axial term. It leaves all earlier Ψ effects in the accumulated reading. It is not a subtraction of a matched galaxy or an inference of missing mass.

## Scope and reproduction

These are three separate trials on one common matter background. Longer delays here use longer paths. The transverse samples are compact, and the leading edge is strongly attenuated. The proof supplies an existence example, with no claim of generic formation, repeated pulses on one disturbed history, or a sustained inward direction of the bulk. The cubes evolve complex Ψ and χ. The signed link is a lattice diagnostic. A wave-built observer's angular measurement and a fixed-scale continuum comparison remain open. **REPRESENTATION AUDIT INCOMPLETE** for physical gravitational lensing.

The [equations and authority hashes](README.md#equation-lock) apply unchanged. See the [dependency map and verification command](REUSE.md), [module audit](AuditV3.lean), [original three-delay comparison](DentDelays.lean) and [earlier persistence result](PERSISTENCE.md). The check uses Lean polynomial identities and real inequalities without simulations.
