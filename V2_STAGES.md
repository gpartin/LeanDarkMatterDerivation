# V2 · From a local dent to a finite-region test

[Signed V1 results](STAGES.md) · [V1 limitations](V1_REVIEW.md) · [Fixed equations, hashes and pins](FOUNDATIONS.md)

## Current status

[Circulating source and isolated probe](RING.md) · [Combined ring theorem](LeanDarkMatterDerivation/RingResult.lean)

Two of the five required deductions are complete. The other three have separate results. For a positive V2 result, one free history must meet all three together.

| Deduction | Verified so far | What remains for V2 |
|---|---|---|
| 1. Boundary | Complete. All internal bonds cancel in the signed estimate. | None |
| 2. Propagation | Complete. The response can spread into a fixed 19-site region while the larger sum cancels. | None |
| 3. Memory | Partial. A periodic current sustains a dent. A finite ring carries current on two layers. | Establish persistent support on the localized history used for 4 and 5. |
| 4. Energy excess | Partial. A separate aligned launch shows a 9–10% excess. The circulating ring undercounts at the first reading. | Show an excess against the actual local energy on the moving history. |
| 5. Motion | Partial. The departing V1 pulse gives a net inward probe gain over a source-free control. Across the whole ring plane, circulation gives less inward transfer than a standing source through layer 4. | Show sustained extra inward response with an isolated, matched probe. |

[Residual dent and material probe](RESIDUAL_PROBE.md) · [Combined theorem](LeanDarkMatterDerivation/WakeWitness.lean)

For identical probe launch data the V1 pulse leaves a lower χ magnitude at the vacated site. Probe phase charge on the dent side increases by between 0.000025259 and 0.000025261 relative to a source-free control. This includes the initial outward signal, all crossing bonds and live backreaction. Matched probes at release give the same net sign. The initial source quadrature is prepared for departure. Zero carrier amplitude at release does not imply zero carrier kinetic energy. The next question for this history is whether the gain persists after the initial response when the full source energy and any returning carrier are included. Keep the original regional cost test on the same history. The source-free control alone cannot demonstrate excess over ordinary gravity.

The four-site ring breaks the previous flat cancellation off axis. Source Ψ stays exactly zero on axis throughout the full history. Reversing the circulation leaves the axial measurement unchanged for all times. The [return proof](RING_RETURN.md) distinguishes the two preparations on layer 4 through the mixed area term. The [whole-plane proof](RING_PLANE.md) finds that the other bonds more than cancel the axial difference. The cumulative deficit is between 3.51 and 3.53 × 10⁻¹⁸. To establish a later excess on this history, the net inward differential across the complete cut must first make up this deficit. Account for possible off-axis carrier overlap and require the regional energy comparison on that same history. Keep the V1 decoder's calibration limits explicit.

[Compact moving source and external probe](COMPACT.md) · [Main comparison](LeanDarkMatterDerivation/CompactResult.lean) · [Propagation delay](LeanDarkMatterDerivation/CompactDelay.lean)

The energy-matched finite square test gives zero extra inward transfer from the sideways phase current throughout the interior observation window. Its first nonzero transfer is outward and occurs after direct overlap. The full signed estimate cancels for any finite layer. This tests a restricted family. The general extra-attraction question remains open.

[Nonaligned proof and control](NONALIGNED.md) · [Combined Lean theorem](LeanDarkMatterDerivation/SheetAudit.lean)

A separate periodic preparation now proves sustained loading by a current-bearing state and an initial inward material transfer. Its launch clock estimates cancel exactly over one period. The original aligned preparation below supplies an independent regional energy comparison. No single history combines an excess beyond ordinary matter with persistent attraction.

## Original design review before calculation

The target is a freely generated excess in the ordinary static C19 inference over the energy actually present within a fixed region, followed by an independent test of inward motion. The V1 launch, both phase signs, populated background, energy convention and v40.5 action stay fixed. Use exact finite sums, identities on the free recurrence and strict bounds on derivatives at zero transferred to a nonzero amplitude interval. No time stepping by simulation, injected later pulses, fitted sources, prescribed χ profile, altered action, discarded negative estimates or external force. V1 remains a separate signed release.

Use the central site and all its 18 neighbors as the first region, chosen before computing the sign. Measure the normalized χ magnitude with the local material observable where its hypotheses hold. The region labels and sum are analytic diagnostics until a distributed sampling protocol is supplied. A signal on a boundary differs from extra source energy, and a clock gradient alone does not establish attraction. No continuum, halo or observational claim is automatic.

## Required deductions in order

1. **Boundary cancellation.** Sum the existing inverse on an arbitrary finite region. Pair internal directed bonds with their reverses. Prove only crossing bonds remain and state when even those vanish. Test against V1's exact compensation.
2. **Propagation.** Derive the next clock readings on the original C19 region and its exterior from the native spring. Count all crossing weights and prove or refute the proposed 261–262 slope at zero. Require a strict finite result and keep the global compensation check.
3. **Collective memory.** Determine which preparations can replenish the boundary gradient without forcing. Derive the signed contributions to persistence and recovery. Test whether these histories actually carry ongoing matter transport. A passing claim needs one free history with repeated activity and an extended response. Adding independent snapshots cannot pass.
4. **Excess.** For each candidate compare the same region and time against the undisturbed history. Include the full two-layer energy, potential and allocated bonds. Establish the sign for a nonzero launch. Retain any negative control. A positive boundary value alone fails this gate.
5. **Motion.** Derive a material probe displacement or inward transfer from the native dynamics relative to a matched control, with the same background and internal observations. Check whether the chosen sector even permits transport. A negative theorem about a restricted sector must stay restricted to that sector.

If a proposed mechanism fails, record the obstruction and run independent checks as diagnostics. Do not treat separate histories as a single successful derivation.

## Findings from the first pass

These deductions use the unchanged [v40.5 action and recorded hashes](FOUNDATIONS.md). The new theorems are in `Dent.Inference.Region`. The V1 article uses only [the signed V1 source](https://github.com/gpartin/LeanDarkMatterDerivation/tree/ff3e89c54ff99c53441060fed1d428f45a967e46). No inference below assumes that a positive estimate produces attraction.

### 1 · Where the signal comes from — proved

[`boundary` and `flat_cut`](LeanDarkMatterDerivation/Boundary.lean) pair the two orientations of every internal bond for any finite region. Each crossing bond contributes twice D times its weight times the difference in fractional clock deficits, taken inside minus outside. Equal deficits at every crossing give zero. A compact dent together with its full neighbor ring has exactly zero total. The static estimator is signed. Clipping negative estimates would destroy this identity.

### 2 · Original one-site history — proved for the next reading

[`Shell`](LeanDarkMatterDerivation/Shell.lean) counts outgoing weight 10 from each face site and 15 from each edge site. [`Frontier`](LeanDarkMatterDerivation/Frontier.lean) derives the next deficits from the spring. [`spread`](LeanDarkMatterDerivation/Enclosure.lean) proves the following for both phase signs and all sufficiently small positive launch parameters s.

| Region | Reading layer | Inferred sum |
|---|---|---|
| Center and 18 neighbors | 2 | Zero |
| Same 19 sites | 3 | Strictly between 261s and 262s |
| Those sites and their next ring | 3 | Zero |

The layer-3 clock reconstruction uses samples through layer 4. The middle row establishes a positive estimate. Comparing it with the energy at layer 3 on this one-site history remains open. The separate preparation in step 4 cannot supply that comparison.

### 3 · Persistence — criterion proved, sustained loading in the nonaligned case

[`drive`, `budget` and `sustained`](LeanDarkMatterDerivation/Budget2.lean) give a necessary and sufficient condition for the sum of estimates over N readings to be positive, assuming nonzero χ at the measured middle layers. Add the field loading, restoring and spatial orientation terms, subtract the temporal turning contribution and compare with the change in the summed first difference of the dent. The exact normalization is in `forcing`. All contributions follow from the free update. A positive total would allow individual negative readings.

[`many_sites`](LeanDarkMatterDerivation/Collective.lean) gives a positive reading from one simultaneous launch across 19 sites. It proves no repeated replenishment. In this aligned sector the oriented area vanishes. The theorem `no_flow` proves that the Ψ phase charge of every finite patch is constant. This prevents the proposed resupply by that current.

### 4 · Energy comparison — proved for a separate collective preparation

[`SharedCut`](LeanDarkMatterDerivation/SharedCut.lean) derives the spring kick when the same Ψ change is prepared across all 19 sites. [`tally`](LeanDarkMatterDerivation/PatchMeter.lean) sums the native energy allocated to exactly these sites at layers 2 and 3. Internal spring differences vanish at layer 2. Crossing bonds, both fields’ motion and the local potential remain in the calculation. The baseline is this history with s = 0.

[`margins`](LeanDarkMatterDerivation/PatchRates.lean) bounds the slopes at zero. The inferred sum has slope in (49560, 49561). The energy increase has slope in (45302, 45303) for q = 5 and (577732, 577733) for q = −5. These are derivatives in lattice units.

[`reported` and `patch_excess`](LeanDarkMatterDerivation/PatchTest.lean) transfer the calculation to local material readings and a nonzero interval. For every sufficiently small positive s, the 19-site estimate exceeds the positive energy increase by **more than 9% and less than 10%** for q = 5. The opposite preparation gives identical readings and a higher energy cost than the estimate. Including the next ring cancels the estimate exactly. This is a single-epoch result. The local records suffice algebraically. Delivering and synchronizing them across the region is a separate physical question.

### 5 · Inward motion — initial transfer proved in the sheet and residual pulse tests

[`frozen_moment`](LeanDarkMatterDerivation/PatchTest.lean) proves every fixed spatially weighted sum of aligned Ψ phase charge stays constant for every update. Choosing a distance weighting cannot reveal inward motion of this quantity. The result leaves energy transport and nonaligned probes undecided.

[The nonaligned witness](LeanDarkMatterDerivation/SheetResult.lean) uses an independent component of the same Ψ field as a live probe on a current-bearing sheet. Including both flanks, the normalized charge centroid moves inward on the first response. Starting from uniform χ instead reverses the sign. The two initial energies differ. The V1 decoder still gives zero across the full launch period.

The [compact follow-up](COMPACT.md) now tests a localized source with two independent controls. The [ring test](RING.md) addresses directional cancellation, retains the energy check and eliminates direct source overlap at the receiver.

## Reproduction

Run `python verify.py` from this directory. [Audit.lean](Audit.lean) imports the development via the root module and checks the compiled declarations. No simulated samples enter the proof.
