# A transient regional overestimate at layer 37

**The signed comparison passes.** For every sufficiently small positive launch in the compact family below, the layer 37 regional estimate is greater than the entire positive forward energy of the same region. In fact, writing S for that static estimate and E for the energy, Lean proves

```
0 < E,      49034 E < S < 49035 E.
```

These are bounds on a ratio. The absolute signals both tend to zero. S is negative at layers 35 and 36, even though the corresponding probe readings point inward. Layer 37 was selected after inspecting the sign window. This is a finite existence result.

## Comparison and controls

* The two initial χ layers equal 19 in the axial coordinate. The two Ψ layers vanish outside the radius-40 box. Only the first two rows specify initial data. Both fields subsequently obey [the unchanged v40.5 equations](README.md#equation-lock).
* [RegionalCheck](RegionalCheck.lean) reconstructs the static estimate from the [V2 material records](../DYNAMIC_INFERENCE.md). At each site the prescribed estimate is 38 times the positive-sign, unnormalized C19 difference operator applied to (19 - ‖χ‖). This is the static first-order interpretation, applied here to a changing history. A time-dependent inversion need not agree. Access to the stipulated measurements is assumed.
* Sum over the centre and all 18 neighbours. Keep outward bonds from every site. Use the identical unilluminated history for the signed sum and energy. The forward energy uses layer 37 and the difference from 37 to 38. It counts both kinetic terms, the well, mixed and self terms, exterior area and χ spring, including substrate energy.
* [RegionalEnergy](RegionalEnergy.lean) factors out the squared launch amplitude from the complete regional energy. [RegionalForward](RegionalForward.lean) uses the exact update to obtain the forward kinetic coefficient. The kernel checks the integer inequalities in `comparisonCodes`. No time series or numerical trajectory enters the proof.
* [RegionalSurplus](RegionalSurplus.lean) transfers the strict bounds to the original nonlinear history by continuity. `DarkMatterReview.regionalSurplus` proves the requested inequality. `DarkMatterReview.combinedSurplus` intersects all conditions before selecting one amplitude. This includes outward transfer, the central depression and the three [delayed optical tests](CENTER.md). Each probe is a separate trial on that preparation.

The LeanPool extension isolates the regional measurement theorem as `Dent.Transient.compact_bias`, reusing C19ClockBias V2. It includes the two earlier signs, compact flat-start conditions, free evolution, energy identity and bounds. The optical comparison remains in the full research proof. See [verification and pins](REUSE.md) and [the prior review](RED_TEAM.md).

The theorem supplies no lower bound on instrument sensitivity, calibrated lensing mass, persistent inward acceleration or halo. **REPRESENTATION AUDIT INCOMPLETE** for a physical gravitational interpretation.
