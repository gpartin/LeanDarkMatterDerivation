# V1 derivation stages

[Overview](README.md) · [Action and pins](FOUNDATIONS.md) · [Stage 3 results](CLOCK_INFERENCE.md)

## Target

Can an inhabitant using the ordinary C19 gravity calibration infer a larger local source than the independently measured present source, because χ still carries a response to previous Ψ activity? The existence claim allows matter to remain. Include its present contribution in the comparison. A local excess and a positive net distant source are separate questions.

## Proof rules and design review

Use v40.5, two committed layers, freely evolving native fields and an unperturbed comparison on the same background. Choose the clock, calibration and energy allocation before comparing signs. Evaluate both readouts on the same solution. Require a nonzero finite-amplitude conclusion for the local test. No prescribed χ dent, fitted force, external source, layer edit, simulation, replay, galaxy fit or assumed halo. No requirement that the material vanish, form a self-bound particle or create an entire stationary galaxy. A transient bias in an equilibrium estimator is a narrower claim than a gravitational force or a distant mass excess.

## 1. Can earlier activity produce a dent? Proved at field level

1.1 [Aligned](LeanDarkMatterDerivation/Aligned.lean) proves full v40.5 stationarity against unrestricted complex variations for the prepared aligned sector. The area term vanishes by alignment. Both fields and the χ spring remain live.

1.2 [Kick](LeanDarkMatterDerivation/Kick.lean) starts with identical χ on the two launch layers and a compact difference in Ψ. The initial pair prepares a return of Ψ to its reference value on layer 2. Theorem `release` derives the changed χ there. Theorem `initial_excess` proves the earlier local Ψ density was higher. This example tests local history dependence. The separate transverse results establish spatial phase transport in other histories.

## 2. Is the response still present at measurement? Proved for one reading

2.1 [Excess](LeanDarkMatterDerivation/Excess.lean) proves a positive clock deficit when Ψ first returns to the background. Layer 3 contributes to the independent energy reading. Residual motion and interactions count. Emptying a region is unnecessary.

2.2 [Meter](LeanDarkMatterDerivation/Meter.lean) evaluates both kinetic contributions, the local potential and the bonds in the gravity library's own two-layer energy. The same present Ψ amplitude can accompany different energies. The earlier persistence proofs remain valid separately. They do not lengthen this reading.

## 3. What does the ordinary gravity rule infer?

3.1 **Proved.** [Decoder](LeanDarkMatterDerivation/Decoder.lean) inverts the ordinary first-order C19 response locally. Check this against the gravity repository's measured point energy and inverse-distance limit. Use the neighboring reference clock on the disturbed solution. The finite-stencil inverse requires access to a synchronized set of clock readings.

3.2 **Proved for the specified estimator.** [Rates](LeanDarkMatterDerivation/Rates.lean) and [Response](LeanDarkMatterDerivation/Response.lean) differentiate the two measurements independently. [Excess](LeanDarkMatterDerivation/Excess.lean) transfers strict margins to small positive launches. Opposite phase preparations give the same clock record and opposite inference errors.

3.3 **Net excess fails for this example.** [Compensation](LeanDarkMatterDerivation/Compensation.lean) sums the central and surrounding inferred sources. [Exterior](LeanDarkMatterDerivation/Exterior.lean) proves the fixed-time distant clock difference has zero inverse-distance coefficient. Never infer a distant excess from the central estimate alone.

## Claim boundary

`Dent.Inference.exists_local_excess` answers the local existence question under the gravity library's normalized χ magnitude clock and static linear calibration. The library energy is a local source proxy. Physical identification with visible matter remains open. For an actual inhabitant, the remaining operational step is to derive how a material instrument obtains these synchronized ratios on this changing background. Check clock drift and signal delays against the proved margin. This step needs no source evacuation. No proof of a galaxy halo, orbital dynamics or a new long-range source is claimed.

## Preserved results on other histories

- [Two-site proofs](EARLY_CONTROLS.md) track phase current and give the immediate rebound and energy checks.
- [Planar launch](LATER_DEPARTURE.md) proves a local contribution survives subtraction of signed bond forces.
- [Three-axis launch](STAGE2_SIGNAL.md) shows finite persistence with deeper outer sites.
- [Single-site launch](POINT_LAUNCH.md) shows a deeper center accompanied by a large residual load.

These results test stricter questions about clearance and shape. They remain in the verification suite and impose no prerequisite on the local comparison.
