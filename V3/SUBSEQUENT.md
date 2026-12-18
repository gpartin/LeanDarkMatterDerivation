# Dark Matter V3 · The wake and a second pulse

**An inward difference can coexist with outward motion in the measured component.** For this prepared pair the second pulse gives a negative transverse reading in both histories. The dent makes the reading less negative. For the first pulse alone, the first slice behind the tip has an inward excess of stored energy and exactly zero net excess lateral energy current during the measured interval.

See [the combined theorem and threshold](DentSubsequent.lean), [the original crossing and equation lock](README.md), [the leading-edge bound](PERSISTENCE.md) and [the provider revisions and build instructions](REUSE.md). The inputs are V405-DM-LENSING-CROSSING-20261218, V405-DM-LENSING-PERSISTENCE-20261218 and V405-LENSING-TRAILING-20261218. The last of these uses a different rotating background. Its late-time sign cannot be imported into this example.

## Test design and scope

The question is whether a local inward excess survives behind the earliest wave, and whether the next pulse automatically bends inward. Use the complete slice for the excess, compare energy with its current, and compare each signed reading with zero as well as with the matched control. Reject a one-sided detector, resetting the lens, prescribing the force, discarding the returning matter or treating two consecutive readings of the same pulse as separate pulses.

The sites store complex triples Ψ and χ on two layers. They follow the [unchanged v40.5 equations](README.md) with centered step 1/19. These are exact Lean deductions with no simulation. The diagnostics use external lattice axes. Positive transverse means decreasing x, toward O from the launch axis x = 1. Depth is y + z. Neither measurement yields an angle in a substrate detector's frame.

## First pulse alone

At the contact layer 2 the strip has depth zero. At layer 3 the fastest edge is at depth 2. On depth 1 count every contributing link, with no restriction to one side of the beam. [DentWake](DentWake.lean) computes the changed transverse amplitude at O. [DentStorage](DentStorage.lean) sums the imported positive carrier energy on the time pair (2,3). With a unit launch the change in its first transverse moment is

```text
r = (|χ_transverse(actual, O, 3)|² − |χ_transverse(control, O, 3)|²) / 4
ΔM = 8 r > 0
```

Here χ_transverse inside the amplitude expression denotes component index zero. The vacuum magnitude is 19. This is an unnormalized moment. The changed link storage is centered around O, inward of the original beam axis. In the same time interval, `entering` and `noLateralExcess` use the provider's signed carrier current into that slice. Every excess contribution originates at O. Opposite sideways displacements cancel exactly, giving zero summed sideways excess. This explains why the moment alone cannot prove a turn. Later times and the slower bulk remain open.

## Distinct delayed pulse

[DentTrain](DentTrain.lean) places a second compact sample one diagonal step upstream, at depths −4 and −2 on the two preparation layers. Its first arrival at the crossing is one update later. The delayed sample uses the same phase and amplitude with transverse components exchanged so it can be read separately. `delayedSamples` checks the samples against the original Maxwell carrier after translation and exchange. Each history is prepared once by exact reversal. No source is inserted during evolution. This is a short, overlapping pair with two polarizations. It does not cover arbitrary spacing, same-polarization trains or two isolated pure Maxwell packets.

The first transverse reading at contact is unchanged by adding the second preparation. Both histories have identical Ψ through the delayed arrival, including its nonzero rebound at O. They differ in the axial χ preparation. No match of total energy or claim of equal gravitating mass is made. The second signal arrives with positive forward transfer on all three diagonal links. Its in-plane transverse reading on layers 2–3 is zero.

[DentTag](DentTag.lean) cancels the common contributions between histories. [DentPairField](DentPairField.lean) computes the actual χ triple at O. [DentRead](DentRead.lean) sums the transverse in-plane projection on layers 3–4. [DentBalance](DentBalance.lean) and [DentReference](DentReference.lean) keep the material contribution in the absolute reading. For a launch amplitude a, write

```text
A = 2a/361
F(v) = −3 (|v|² − 361)⁵ / 19⁸
ΔF = F(χ(actual, O, 3)) − F(χ(control, O, 3))
K₂(control) = −(1/19)² A² (409/361)
K₂(actual)  =  (1/19)² A² (ΔF − 409/361)
```

The threshold 409/361 is the returning material density 1 plus its area contribution 2 × 24/361. It comes from this preparation. [DentDensity](DentDensity.lean) and `smaller` prove 0 < ΔF < 409/361 for the unit launch. Thus

```text
K₂(control) < K₂(actual) < 0.
```

The second pulse shifts inward relative to its control while both readings point outward. The comparison is between two two-pulse histories. It does not isolate the first pulse as the cause of the second pulse's response.

## What remains

For a causal memory claim, compare otherwise matched histories with and without the leading packet while retaining the same probe and material preparation. For sustained lensing, track the signed current and energy exchange of the slower outgoing portion over a growing range of delays. A physical angle requires separated wave-built detectors, independent material calibration and a fixed-scale continuum comparison. **REPRESENTATION AUDIT INCOMPLETE** for a lasting lensing surplus.
