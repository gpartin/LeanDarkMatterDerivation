# Dark Matter V3 · Delays through a low-load wake

**The three first-contact readings do not all point inward.** With the same underlying compact matter preparation and three different launch distances, the signed transfer between the two sampled sites is outward, outward, then inward. The incremental response of the crossing itself points outward all three times. This conclusion concerns one transverse link in the leading part of each probe.

[Combined theorem](DentDelays.lean) · [Delay measurements](DentDelayRead.lean) · [Empty-site criterion](DentClear.lean) · [Provider result](../STAGE2_SIGNAL.md) · [Build and pins](REUSE.md) · [Unchanged equations and authority hashes](README.md)

## Which question this answers

The earlier [two-pulse calculation](SUBSEQUENT.md) used an isolated crest that rebounds. Waiting an additional update cannot be assumed to clear it. The [single-site construction](../POINT_LAUNCH.md) also retains substantial phase charge. Here we instead use the existing [three-axis departure theorem](../LeanDarkMatterDerivation/Signal.lean) on its native v40.5 background. The V3 one-update case is a different experiment and should never be plotted as the first point in this series.

The target is an observed transverse sign at a fixed pair of sites after outward material transfer and with a residual axial deficit. Require forward incidence, a common nonzero matter amplitude at all three delays, local agreement up to contact, an explicit low-load bound and separation of incoming and incremental signals. Exclude material deletion, a held dent, later injection, runtime projection, prescribed bending, simulation and combining signs from unrelated backgrounds. Compare both signs with zero.

## Preparation and clearance

Cubes store two complex triples Ψ and χ with two committed layers. Use the provider's compact Ψ profile and unmarked axial component χ[2] = 19 on both initial layers. The provider proves positive initial phase charge and outward phase flux exceeding half that charge in the early measurement at each site of the central 3 × 3 × 3 box. Its residual χ deficit is positive, growing and **larger at the outer site** in the three readings. This establishes outward transfer and low residual load. It does not show permanent absence of material.

[Flight](DentFlight.lean) prepares a transverse pair along the x face from x = 0 to x = 1. The pair starts at y = z = −m on layer 1, with the preceding diagonal sample on layer 0. The two amplitudes use the real unit front and the rear phase of the compact Maxwell carrier. Only χ component zero is superposed. The axial component remains live and unmodified at launch. These are finite transverse samples, without a claim of an exact plane wave or of an isolated outgoing Maxwell eigenmode. Each delay is a separate free history. There is no reset at the detector and no earlier optical pulse in these histories.

[Arrival](DentArrival.lean) proves by induction that the probe has not altered the local matter or axial field at first contact. The first perturbation is parallel to the matter component, so it leaves the exterior area unchanged on that layer. The fastest diagonal C19 route has one incoming bond. [Window](DentWindow.lean) transfers this argument to the same measurement plane for each delay. The full v40.5 recurrence evolves the fields, including their subsequent reaction to the probe.

For any positive comparison factor M, the proof selects a single sufficiently small, positive matter amplitude that works across all delays and a band of positive probe wave numbers. The material amplitude may shrink as M grows. On arrivals 7 and 8, `clearedVisit` bounds M times the incoming two-layer Ψ load in the illuminated history by the preceding positive axial deficit. This counts Ψ amplitude and backward velocity. Arrival 6 is the first low-load background layer and lacks that same backward-pair certificate. None of the three examples assumes exact zero matter. The arbitrary ratio is in native units and gives no lower bound on detectability.

## What the two signs mean

The axis is x = 0. Inward means toward it from x = 1. Each measurement uses the arrival and following layer at the same two sites, with the provider's signed carrier bracket. [Ray](DentRay.lean) and [Rim](DentRim.lean) derive the accumulated reading. All C19 neighbors enter. The leading transverse amplitude is Aₘ = (2/361)ᵐ. The upstream offset is m, the arrival layer is m + 1 and the compared upstream reading comes from the same launch.

| Offset m | Arrival | Total transverse reading | Last increment | Backward low-load bound |
|---:|---:|---|---|---|
| 5 | 6 | Outward | Outward | Open |
| 6 | 7 | Outward | Outward | Proved |
| 7 | 8 | Inward | Outward | Proved |

Write D = 361 − |χ[2]|² and p for the local matter amplitude in the provider's transverse sector. [Transit](DentTransit.lean) gives the local coefficient and [Clear](DentClear.lean) gives the exact change.

```text
F(i,A)   = −|pᵢ|² − 3 (A² − Dᵢ)⁵ / 19⁸
Jₘ       = signed transverse link reading, inward positive
ΔJₘ      = Jₘ − (2/361)² Jₘ₋₁
         = (1/19)² Aₘ² [F(inner,Aₘ) − F(outer,Aₘ)]
```

When both material amplitudes vanish at the crossing, the increment is inward exactly when the inner axial deficit exceeds the outer one. Equality gives zero and the opposite ordering gives an outward increment. This conditional result holds for arbitrary positive delays in the declared geometry. With material present, the two matter-density terms also enter. A low load relative to the deficit alone does not control the fifth power. The proof keeps both terms.

For the three measured signs, [Optical scale](DentOpticalScale.lean) factors the exact finite-amplitude expression using the divided difference of a fifth power. [Certificate](DentCertificate.lean) reuses the existing eight spatial coefficient proofs. [Signs](DentSigns.lean) checks the six integer inequalities in the Lean kernel, then transfers the strict signs by continuity to nonzero matter amplitude. The measured signs are exact, even though the perturbation and leading signal can be extremely small. At arrival 8, an earlier inward contribution outweighs the outward final increment.

## Claim boundary

The signed link is a lattice diagnostic. No wave-built telescope, physical angle or fixed-scale continuum comparison has been derived. The change in launch distance also changes the path, so the flip in accumulated sign cannot be attributed to elapsed time alone. The slower bulk, later releases from a fixed emitter and repeated pulses through an optically disturbed wake are open. **REPRESENTATION AUDIT INCOMPLETE** for lasting gravitational lensing.

The relevant earlier findings are V405-DM-LENSING-SUBSEQUENT-20261218, V405-DM-LENSING-PERSISTENCE-20261218 and V405-LENSING-TRAILING-20261218. The new import is LeanDarkMatterDerivation.Signal at the existing Dark Matter pin. The lensing provider continues to own propagation geometry and the carrier bracket. The new consumer owns the delay signs and arbitrary-delay local criterion.
