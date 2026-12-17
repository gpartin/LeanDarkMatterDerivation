# Compact current and external probe

## Preflight and decision rule

Keep [the pinned action, update, energy and hashes](FOUNDATIONS.md) unchanged. Work downstream of C19Core, LeanGravityDerivation and the local V1 and V2 continuity, transport, geometry and boundary results. Use analytic identities of the free update. No simulations, replayed traces, external force, held χ, fitted excess, deletion of negative readings or extra field.

Ask whether a finite source with nonzero Ψ phase current creates a sustained **additional** inward response outside its initial support. Compare with a preparation at the same sites with identical initial energy per site, density, χ, probe and initial phase charge, but zero transverse current. This is a control for the incremental role of motion. A control made from the same substrate can also dent χ. An ordinary-gravity prediction from the calibrated static inverse is a separate comparison.

* Native level. Verify free evolution against unrestricted variations. Establish finite support, nonzero current, actual dent formation, probe separation and initial energy equality including every incident bond.
* Operational level. Compare the complete probe and clock histories and all signed C19 crossing currents between the external samples. Require a strictly greater inward transfer over consecutive readings to count an additional pull. Check the full finite region, including compensation. A one-step sign or a clock gradient alone fails.
* Continuum level. The lattice diagnostic uses layer and site indices. Interpreting an excess as gravity additionally requires a calibrated ordinary-source baseline, material distances and fixed-scale convergence. An arbitrarily long finite window with increasing source size does not establish an infinite-time result for one fixed source.

## Result

[The combined theorem](LeanDarkMatterDerivation/CompactResult.lean) is `Dent.Compact.compact_comparison`. The moving pattern gives **zero additional inward probe transfer** relative to a standing transverse pattern over the entire interior observation window. The first nonzero transfer is outward for both. The weak static clock estimator at the nearest receiver falls relative to a probe-only control even as the local energy increases. This example fails the proposed extra-attraction test.

### Preparations

[CompactSource](LeanDarkMatterDerivation/CompactSource.lean) clips the source and probe only at initialization, on an infinite lattice. For any integer half-width k ≥ 5, the source occupies a square of (2k+1)² sites on x = 0. The probe occupies the corresponding squares on x = 1 and x = 2. The isolated coordinate choice is a lattice diagnostic. Layer 0 has zero source amplitude and probe amplitude −i on its support. Layer 1 has probe amplitude 1 there. Both χ layers start at 19 everywhere, with no prescribed dent. The centered time increment is h = 1/19. The three preparations differ only in Ψ component 0 on layer 1.

| Preparation | Source amplitude on the square | Purpose |
|---|---|---|
| Travel | i raised to the integer y | Signed transverse phase transport |
| Standing | Periodic sequence +1, +1, −1, −1 in y | Same initial intensity, energy, phase charge and probe with zero central transverse current |
| Reference | Zero | Isolate probe spreading and the change in energy |

The first two have equal [native energy](LeanDarkMatterDerivation/CompactSource.lean) at **every site** on layers (0,1), including the potential and incident bond allocation. The launch energy increment over the reference is 361/2 per loaded site and zero elsewhere. Both begin with zero source phase charge. [CompactLoading](LeanDarkMatterDerivation/CompactLoading.lean) proves positive transverse current at the center on layers 1 and 2 and a depression in χ on layer 2. [CompactEdge](LeanDarkMatterDerivation/CompactEdge.lean) gives a nonzero signed sum of 8h² leaving the upper rim site at launch. This is a phase current carried by Ψ. No orbiting or self-bound body is assumed or established.

### Why the current adds nothing here

Both patterns have unit modulus. The y neighbors on either side sum to zero. The [C19 response](LeanDarkMatterDerivation/CompactPhase.lean) acting on the carrier consequently reduces to 20 times the central amplitude minus 4 times the sum of the two adjacent x amplitudes, with the same phase pattern carried along. Multiplication by the conjugate carrier removes that pattern from the reciprocal χ force. The direct Ψ intensity is also identical. The complete probe and χ equations, including the probe reaction, agree in the interior. This reduction uses [Duo](LeanDarkMatterDerivation/Duo.lean) and the pinned unrestricted variational theorem. No averaging or continuum assumption is needed.

[CompactCone](LeanDarkMatterDerivation/CompactCone.lean) transfers the identity to the finite sources by induction. At layer n, the histories agree in probe amplitude, χ and source intensity throughout every centered box of radius r with r+n ≤ k. [CompactMeter](LeanDarkMatterDerivation/CompactMeter.lean) includes all face and edge bonds crossing toward x = 2 from R = (1,0,0). Inward is positive toward the source. For n+2 ≤ k the difference between the two measured currents is exactly zero. The theorem `integrated` gives zero for every weighted sum within that window. A desired last layer N calls for k ≥ max(5,N+2). No claim is made about later edge effects for a fixed k.

### What the receiver actually sees

* [Probe alone](LeanDarkMatterDerivation/CompactReference.lean) has zero transfer on this cut throughout the window by reflection symmetry. [With either source](LeanDarkMatterDerivation/CompactSign.lean) the transfer vanishes at layers 1 and 2 and is strictly outward on layer 3. The sign follows from exact identities on the first two free updates. This is a local, signed phase-charge flux, not a center-of-mass acceleration.
* [Propagation delay](LeanDarkMatterDerivation/CompactDelay.lean) holds for arbitrary initial probe shapes with matching probe and χ layers, zero prior source, and new source confined to x ≤ 0. At x = d > 0 the source channel is still zero through layer d. Probe and χ agree with the source-free control through layer d+1. At R the source amplitude actually reaches 8/361 on layer 2. The layer-3 signal therefore follows overlap. This bound does not determine the arrival time of a nonzero amplitude for every source.
* [Near-receiver comparison](LeanDarkMatterDerivation/CompactGravity.lean) applies V1's signed static estimator on layer 2. The change relative to the reference is −12 D × 401/(19 × 361 × χref), strictly negative. [CompactCost](LeanDarkMatterDerivation/CompactCost.lean) proves the change in native energy at R on layers (1,2) is **+3 + 32/361** in lattice units. Both measurements include neighboring sites, so a nonzero estimate can appear before the local clock itself changes.
* For every finite layer n, the estimator sums to zero over the centered box of radius k+n+1 by [V2 boundary cancellation](LeanDarkMatterDerivation/Boundary.lean). This last statement holds even after the central comparison window ends. It concerns the complete enclosing region, not every smaller region or a joint large-distance and late-time limit.

### Interpretation and next discriminator

The standing preparation is ordinary matter under the same action and can also support dents. It isolates the incremental effect of this transverse current. It does not define a universal ordinary-gravity force. The [existing gravity calibration](LeanDarkMatterDerivation/Decoder.lean) assumes a weak, decaying perturbation on a populated reference background. This compact example starts at χ = 19. Applying the same estimator here is a diagnostic. Its sign cannot be converted into a physical gravitational mass by fiat.

The next informative source would have genuine variation of the current along the sheet, or a finite curved profile with the source boundary in causal contact with the receiver. First check whether the same unit-modulus cancellation still applies. Require an independent energy comparison and separate direct source overlap from a delayed probe response. No sustained gravitational acceleration or general impossibility of a halo has been proved.

Run `python verify.py` at the repository root. It builds the full local hierarchy and checks compiled declarations, imports and allowed foundations. See [Foundations](FOUNDATIONS.md) for the exact pinned revisions, unchanged equations and authority digests.
