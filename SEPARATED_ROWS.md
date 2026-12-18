# V2 · Isolated material detector

## Preflight

Use the [unchanged v40.5 equations and hashes](FOUNDATIONS.md). The [preceding test](V2_CALIBRATION.md) failed the isolation gate. This is a new witness test. Preserve all prior results.

1. Prove the invariant alternating rows from the original coupled recurrence. No source and probe contact in the measurement domain, including the history that can influence the detector. Require explicit χ arrival relative to the probe alone. Use finite initial support and prove the domain of the comparison.
2. Use moving and standing sources with the same initial support, energy allocation, probe, χ and phase charge. Compare source current and dent formation. Distinguish a change in spatial bond loading from a change in current alone.
3. Compare all signed material currents across the detector, including edge bonds and cumulative readings. A positive claim requires sustained inward transfer beyond the matched source and an independent excess on that history. No simulation, frozen field, added forces, manual cancellation during evolution, selected bond or extrapolation past the domain of proof.

The substrate evolves Ψ and χ. Probe phase transfer and the local clock are internal field observables. The lattice geometry locates the measurement externally. A physical halo or continuum gravitational interpretation would require further calibration and fixed-scale convergence. **REPRESENTATION AUDIT INCOMPLETE** for physical gravity.

## Verdict

The detector registers a nonzero χ change and inward probe transfer without direct source contact. Transfer is higher than for one standing control. A second standing control matches the moving source's full local energy throughout the protected window and reproduces its entire detector signal. **The additional inward transfer over that closer match is exactly zero.** This preparation fails the motion requirement for a positive V2 result.

The [combined proof](LeanDarkMatterDerivation/RowVerdict.lean) includes `Dent.Rows.verdict`, `source_flow` and `matched_window`. The [summed comparison](LeanDarkMatterDerivation/RowMeter.lean) is `all_totals`.

### 1. Separation and χ arrival

Use a finite square source on x = 0 and two finite probe sheets on x = 1 and 2. Only the initial data are clipped to a box of integer half-width d ≥ 7. Both χ layers equal 19. Source and probe are components of the same native Ψ vector. The probe starts with phases −i and 1. The carrier starts at zero and then takes its prepared spatial pattern. There are no further interventions.

On even y rows the carrier has alternating signs every two rows. On odd y rows the probe has the corresponding alternating signs. Both occupy every other row. Along z the carrier takes one of the following patterns. The probe has no z variation inside its initial patch.

| Preparation | Repeating carrier phases along z | Role |
|---|---|---|
| Traveling | 1, i, −1, −i | Nonzero signed phase current at the source on layers 1 and 2 |
| Uniform standing | 1, 1, 1, 1 | Equal initial energy, different spatial gradients |
| Alternating standing | 1, 1, −1, −1 | Equal initial energy and the same neighbor sum as the traveling pattern |
| Probe alone | 0 | Reference for self-response |

[Geometry](LeanDarkMatterDerivation/RowGeometry.lean) and [the coupled law](LeanDarkMatterDerivation/RowLaw.lean) prove the two opposite contributions to an empty row cancel for each field component. The χ spring still links the rows. The full directed stencil, flat well and both Ψ components remain live. The [finite-domain proof](LeanDarkMatterDerivation/RowCone.lean) transfers these identities to the compact launch by induction. In a box of radius r at layer n the result holds for r+n ≤ d. A cut or a forward energy comparison needs r+1+n ≤ d. No conclusion is drawn for the outer rim after its influence arrives.

At (1,1,0) the source component vanishes throughout the certified window. The squared clock reading equals the probe-only reading at layer 2. At layer 3 it is strictly lower for the traveling preparation than for the uniform source, and lower for both than for the probe alone. This uses the normalized clock based on χ magnitude. The result is a local field readout given the calibration and sample access assumed in [the V2 review](V2_CALIBRATION.md).

### 2. Control quality

[Launch](LeanDarkMatterDerivation/RowLaunch.lean) proves equal sitewise energy on the initial pair (0,1), equal zero carrier phase charge, and the distinction between actual phase transport and a standing pattern. The source support and all initial probe data are the same.

The initial energy convention evaluates spatial terms on layer 0, before the carrier appears. The [source area bond energy at the origin](LeanDarkMatterDerivation/RowCost.lean) on layer 1 is 10 for the uniform case and 14 for both other sources. This difference invalidates attributing the comparison with the uniform case to current alone.

The [stronger energy check](LeanDarkMatterDerivation/RowMatch.lean) proves equality of the complete native energy for the traveling and alternating standing sources at **every** protected site and layer. It includes both kinetic terms, all local terms, the spring and the directed area bonds. For both patterns the two z neighbors sum to zero. The χ response to the source contains the conjugate phase, so the remaining phase cancels. The source current distinguishes the patterns. Probe amplitudes, χ and source intensity do not.

### 3. Signed transfer

The receiver measures the sum of probe phase currents across x = 1 toward the source, at the aperture based at (1,1,0). The [cut proof](LeanDarkMatterDerivation/RowMeter.lean) includes the face and all four crossing edges. Two edge terms vanish by the row symmetry. The surviving total weight is four. This is a local aperture. The comparison between the two closer matches also holds for **any finite sum of protected apertures and times**, so a different weighting of these identical readings cannot create an excess.

| Layers | Uniform standing | Traveling | Alternating standing |
|---|---|---|---|
| 1, 2 | Zero | Zero | Zero |
| 3, 4, 5 individually | Inward | Strictly 1–3% greater than uniform | Exactly equal to traveling |
| 1–5 summed | Positive | Greater than uniform | Exactly equal to traveling |

The probe alone gives zero at layers 3–5. [Arithmetic](LeanDarkMatterDerivation/RowArithmetic.lean) and [encoding](LeanDarkMatterDerivation/RowEncode.lean) prove the scaled polynomial expressions against the action-derived fields. The Lean kernel checks [integer inequalities](LeanDarkMatterDerivation/RowBounds.lean). [Scaling](LeanDarkMatterDerivation/RowScale.lean) and [the final brackets](LeanDarkMatterDerivation/RowResult.lean) transfer those inequalities to native observables. These are exact finite deductions, with no simulated trajectories, fitted coefficients or floating-point thresholds.

### Scope and decision

The matching stationary pattern also produces a dent. This comparison isolates a possible extra effect of the phase current. It cannot rule out an effect shared by the two sources, or isolate a residual from a still-present load. This test proves neither a persistent gravitational acceleration nor an apparent mass excess. The matched motion condition already fails, so V2 remains open. Extending the same symmetric interior in time by increasing d preserves the equality. A future discriminator would need different source histories with matched present matter, different surviving χ disturbances and a separated probe. No equation change follows.

Run `python verify.py --packages=.lake/package-overrides.json` in the shared checkout, or `python verify.py` with the pinned dependencies.
