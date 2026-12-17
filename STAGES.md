# V1 derivation stages

[Overview](README.md) · [Governing equations and proposed first lemma](FOUNDATIONS.md)

## Work backward from the claim

A lower value of χ at one site could be a passing disturbance. A persistent but spatially uniform change could shift every clock together. Even an ordinary compact source produces a response outside its own volume. The proof therefore needs three distinguishable facts, all about **one freely evolving history**.

1. The source creates the change and moves away.
2. A spatially extended change survives its departure.
3. The remaining contrast would make an observer infer an extended excess over the present visible source.

All steps marked **open** are proposed obligations. Proposed Lean names describe the intended interfaces. The [import ledger](FOUNDATIONS.md#existing-proofs-and-their-limits) lists what is already available.

## Proof rules

- Use two committed initial layers and the exact v40.5 recurrence. No subsequent input, source deletion, externally moved matter, damping, field reset, held χ, runtime projection or change of action.
- Choose a prepared state for which the argument is tractable. Fix the source definition, clocks, sampling regions and inference procedure before looking at the sign of the residual. A parameter may be chosen to exhibit existence. It cannot specify the desired residual, lifetime, missing mass or radial shape.
- Work with identities, symmetry, induction, finite sums, analytic inequalities and exact arithmetic in Lean. A finite closed-form example is allowed. No simulated trajectories, replay certificates, numerical curve fits or galaxy datasets are proof inputs.
- The initial control is the same background without the launch, evolved freely. Calibration histories establish a reading rule only. A second history cannot supply a missing part of the witness.
- Use lattice sites and update indices to prove dynamics. An observer uses ratios of substrate readings. V1 compares finite regions at one resolution. It makes no continuum claim and assigns no metres or seconds to a cube or tick.

## 1. Matter passes and produces a dent

**Question.** Can a concentration carried by Ψ depress χ and then leave the affected region under the two native equations?

**1.1 · Open · Derive the initial response.** Begin with the zero-profile rotating reference from the gravity proof. Its Ψ background is populated. Perturb only Ψ on a bounded set. Leave both initial χ layers equal to the reference. First check the transverse one-site identity in Foundations, including the effect of the reciprocal area term on the direction of χ. Compare squared norms with the reference. Lift the identity to the chosen packet's loading region or replace the trial packet if its spatial terms cancel the depression.

**1.2 · Open · Establish actual transport.** Define an excess matter reading independently of the χ dent. Start with excess Ψ density over the rotating bath together with a two-layer transport witness, such as an outward bond energy transfer derived from the action. Prove that the moving excitation carries the identified load. A dip in an oscillating amplitude, a change of basis or the motion of a maximum is insufficient. Keep the longitudinal bath, transverse pulse and any residual material load distinguishable. If the diagnostic only identifies a field pulse, report that narrower result until its matter interpretation is justified.

**1.3 · Open · Prove passage and clearance.** Construct a compact launch on two layers, with its outgoing phase or velocity fixed initially. Use the C19 domain of dependence to restrict the symbolic calculation to a finite region. For a symmetric launch group sites only when the update preserves that symmetry. Prove the load enters or occupies the region, depresses χ, moves outward across its boundary and falls below a derived bound there. Bound any return during the reading window. Ambient Ψ may remain. Prove any residual or displaced matter contribution small enough to charge against the final comparison. An observation point outside the matter distribution is not by itself a departure proof.

**Deliverable:** `passage_creates_dent` supplies one free history, its reference, a loaded interval, a clearance event, a positive dent and a bound on remaining visible loading. All later steps use these same objects.

**Failure check.** A parallel Ψ perturbation may keep the exterior area zero and fail to travel. A transverse launch may travel but leave a large local load. Reject either as a passage witness if it misses the required result. Do not remove the source manually.

## 2. A measurable, extended dent survives

**Question.** After the source leaves, is there a time during which surrounding clocks can actually measure a remaining spatial pattern?

**2.1 · Open · Bound what fills the dent.** Subtract the freely evolved control from the exact centered χ equation. Retain the previous-layer velocity, local restoring force, remaining Ψ load, area coupling and full vector spring. Use the exact summed recurrence in Foundations to bound the change after clearance. Derive the time window from the field data and inequalities. The flat vacuum well alone gives no lifetime on a populated background.

**2.2 · Open · Show spatial extent.** Choose nested three-dimensional sampling regions around the cleared source location. Use at least three distinct radial bands for the two comparisons in Stage 3. Define their angular coverage and averaging weights independently of the response. Prove a positive depression across a region of nonzero width and a difference between bands during the same interval. Use C19 symmetries or explicit bounds on directional variation. A single trail, one favorable ray, or one isolated depressed site cannot establish an extended halo. Do not assume spherical symmetry of a cubic lattice.

**2.3 · Open · Establish usable persistence.** Show the interval starts after clearance and spans at least one complete local measurement with two separated readings. Bound the contribution from direct passage of the original packet, prompt outward propagation and residual Ψ. Keep any independent χ disturbance in the energy accounting. If the reading exists only on the passing front, stop at a propagating signal. A weak dent can spread quickly through the spring even when the local restoring force is small.

**Deliverable:** `extended_dent_after_passage` proves nonzero duration, spatial contrast and clearance together. It exports strict bounds for the readout and includes the zero-launch control. No assumption of permanent memory or irreversible relaxation is needed.

## 3. An observer infers an extended excess

**Question.** Would the remaining signal be interpreted as additional gravitating matter using the same calibration as ordinary matter?

**3.1 · Open · Derive the observable.** Start with the gravity library's normalized magnitude clock, `C = ‖χ‖ / 19`. Its definition is available. Its interpretation as a running clock on this new history requires proof. Construct a substrate clock or phase comparison and show how its readings recover the contrast, including errors from the varying background. Use native timing or ruler ratios to identify the bands. Fix a reference clock and synchronization protocol. Compare each reading to its matched ordinary background. A raw array of χ values or counted site separations alone gives only a field diagnostic.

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
