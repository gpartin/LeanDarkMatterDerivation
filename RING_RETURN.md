# Does the ring affect the isolated detector after the first response?

## Decision rule before calculation

Reuse [the free ring](RING.md), [V2 criteria](V2_STAGES.md), the [unchanged v40.5 equations and pinned libraries](FOUNDATIONS.md). Test layer 4, the first layer after the proved phase-independent response. No simulation, sampled trace, held field, imposed force, phase reset, omitted bond or fitted parameter.

* Native dynamics. Derive exact algebraic expressions for the C19 sums at the two receivers using the existing spatial masks and reciprocal χ reaction. Compare the direct spring with the exterior-area bond term, retaining both. Keep the carrier zero on the axis by the existing symmetry proof.
* Operational readout. Compare the same signed axial probe flux, positive toward the ring, for circulating and standing launches with the same initial energy at every site. Check response relative to each control and the absolute sign separately. Inspect the χ clock squared and the role of the off-axis terms. Require exact signs in Lean.
* Interpretation. One new reading can establish the arrival of an interference signal. A local bond transfer alone cannot identify acceleration. Sustained inward excess, a matching regional energy comparison on the same history, and any physical-scale gravity claims remain separate. Report the layer index as a discrete diagnostic.

## Result on the same two launches

Yes. The difference first reaches the signed probe measurement between the two samples on layer 4. Source Ψ remains zero at every point of the detector axis on every layer. The probe is a different component of the same live Ψ. It can spread off axis and interact there. This isolation removes direct carrier overlap *at the two samples*.

Use positive for transfer toward the ring. [The combined theorem](LeanDarkMatterDerivation/ReturnResult.lean) and the entries below bound a single bond's signed phase-charge transfer in the [native normalization](LeanDarkMatterDerivation/Flow.lean). Layer numbers refer to the two prepared layers 0 and 1 and the subsequent free evolution.

| Layer | Circulating (1, −i) | Standing (1, 1) | Circulating minus standing |
|---|---|---|---|
| 1 and 2 | Zero | Zero | Zero |
| 3 | Outward, magnitude below 4 × 10⁻⁹ | Identical | Zero |
| 4 | Inward, between 1.635 × 10⁻⁶ and 1.636 × 10⁻⁶ | Inward | Between 1.63 × 10⁻²¹ and 1.64 × 10⁻²¹ inward |
| 3 and 4 together | Net inward | Net inward | Same difference as layer 4 |

The circulating launch has a **higher squared local clock rate** at the near sample on layer 4. Under the clock-deficit convention this is a smaller local deficit than in the standing control. A regional inference uses a signed sum across a boundary. The one-site clock ordering alone cannot tell us the sign of that sum.

The [whole-plane comparison](RING_PLANE.md) shows that the surrounding bonds more than cancel this positive excess.

## How the signal gets back

At layer 3, compare the 18 directed neighbors of the near sample. The weighted differences of χ alone agree between the two histories. The weighted differences of the probe amplitude alone agree as well. But each site multiplies its own χ and probe amplitude *before* the weighted sum in the exterior-area term. Products retain correlations that separate averages lose.

[The four edge contributions](LeanDarkMatterDerivation/ReturnCuts.lean) with C19 indices 6–9 account for the entire difference in that sum. In the center-minus-neighbors convention the change in the stencil is the negative of the change in those four products. This equality allows cancellation elsewhere. [The receiver identities](LeanDarkMatterDerivation/ReturnPath.lean) give the corresponding statements on the native fields. At layer 4 the far endpoint still has the same probe area in both cases. The near endpoint changes, and so does the current. Reversing the winding still preserves axial flow by [mirror symmetry](LeanDarkMatterDerivation/RingMirror.lean).

## Reproduction and scope

* [Integer pairs](LeanDarkMatterDerivation/ReturnAlgebra.lean) represent complex numerators. [Clearing denominators](LeanDarkMatterDerivation/ReturnForce.lean) in the unchanged update with step 1/19 maps a common denominator D to 19¹⁰ D¹¹. The sixth-power well, both area reactions and the direct χ spring all enter.
* [Mask identities](LeanDarkMatterDerivation/ReturnMasks.lean) use D = 6859 on layer 2. [Axis identities](LeanDarkMatterDerivation/ReturnAxis.lean) use the exact axial carrier zero. The next denominators are 19⁴³ and 19⁴⁸³. The proof compares algebraic expressions by kernel reduction on integers.
* [Scaling](LeanDarkMatterDerivation/ReturnReadout.lean) converts the numerator of the imaginary product back to the existing flux by multiplying by −4 and dividing by 361² D⁴. [The result](LeanDarkMatterDerivation/ReturnResult.lean) combines exact bounds with the earlier [matched-launch theorem](LeanDarkMatterDerivation/RingResult.lean). Run `python verify.py` to build and audit the complete proof tree. The [equations and SHA-256 records](FOUNDATIONS.md) are unchanged.

The excess is roughly one part in 10¹⁵ of the layer-4 reading. This is a proof of sensitivity to the prepared phase pattern. The two histories differ in interference as well as circulation. A common inward signal cannot be credited to circulation. The squared clock is the existing χ-based readout, with no new reconstruction from detector samples proved here. No acceleration, halo, gravitational mass excess, fixed-scale continuum limit or observational match follows from this bond alone.
