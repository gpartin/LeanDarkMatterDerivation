# V2 · Can an isolated probe distinguish prior loading?

## Design review before the proof

The finish line is an apparent gravitational excess beyond actual regional energy together with sustained additional inward transfer, on one free history. Keep the [v40.5 action and hashes](FOUNDATIONS.md), h = 1/19 and the separated rows reduction. Use exact identities and kernel inequalities only. No simulation, forced motion, prescribed χ dent in the loaded history, later pulse injection, calibration to a desired answer or dropped crossing bonds.

* C2. Prepare a finite distributed carrier on adjacent sheets, a quadrature probe and flat χ. Choose the older carrier layer by reversal so the next layer has a node. Require incoming current, a free return, repeated loading and a residual across the node. Keep the actual χ velocity. A node does not erase carrier kinetic energy.
* C3. Compare both sides of the source slab, including both row classes and all C19 crossings per transverse period. Distinguish a residual contrast from an exterior force. The protected interior of a large finite patch gives no control over its outer rim.
* C4. Launch an independent fresh control at the node using the same two Ψ layers. Take both χ layers from the probe-only background. Prove source and probe separation and account for the complete energy, including differences in χ. Check whether this matched source can calibrate an ordinary response.
* C5. Test signed probe transfer on the first two layers after the matched pair. Include the prior readings. Reject a zero ordinary calibration, direct contact or a transient signal used as a mass conversion without justification.

The lattice evolves the two native fields. Probe phase transfer and local clock ratios are substrate observables. Sheet locations and layers are external diagnostics. No continuum or physical halo claim follows. **REPRESENTATION AUDIT INCOMPLETE** for physical gravity.

## What changed from the previous comparison

The [previous row test](SEPARATED_ROWS.md) changed the source phase pattern while preserving the entire χ history. This test changes the history of loading while matching two consecutive layers of both Ψ components. The detector distinguishes them. The energy comparison still fails to establish an apparent surplus.

All names below are in `Dent.Reload`. The substrate, constants, update and SHA-256 provenance remain those in [FOUNDATIONS.md](FOUNDATIONS.md). The new proof uses the existing [separated-row reduction](LeanDarkMatterDerivation/RowLaw.lean) and [finite-domain transfer](LeanDarkMatterDerivation/RowCone.lean).

### C2 · A return before recovery

In the finite initial box of half-width d ≥ 7, use even y rows for the carrier and odd y rows for the probe. The carrier has the existing traveling pattern along z. Its second prepared layer has profile i at x = −1 and 1 at x = 0. The probe has the existing pair at x = 1, 2 with older phase −i. Both χ layers start at 19. The fields outside the initial box take their background values. No boundary is held during evolution.

[ReloadLaw](LeanDarkMatterDerivation/ReloadLaw.lean) constructs the older carrier by solving the centered recurrence backward for a zero carrier on layer 2. This prepares the timing of the node. The dent, its continuing change and detector response are consequences of free evolution. The older layer has amplitude 4/361 at x = 1, which disappears on layer 1 as the central intensity increases. The carrier returns with the opposite amplitude on layer 3. This is a finite concentration and return. No theorem says that an arbitrary distribution will clump this way.

The [flow proof](LeanDarkMatterDerivation/ReloadFlow.lean) sums all 18 directed currents at the center. The net incoming phase current and radial loading are both positive on layer 1, zero on layer 2 and positive again on layer 3. The earlier [live response identity](LeanDarkMatterDerivation/LiveScale.lean) accounts for acceleration, the well, the full spring and the local and area interactions.

| Original layer | Relative index | Central deficit 19 − ‖χ‖ | Inward probe phase transfer with prior loading | Fresh control |
|---|---|---|---|---|
| 2 | 0 | 0.059–0.060 | Zero | Zero |
| 3 | 1 | 0.105–0.120 | Outward | Zero |
| 4 | 2 | 0.140–0.250 | Inward | Zero |
| 5 | 3 | 0.250–0.500 | Inward | Outward |

The [release bounds](LeanDarkMatterDerivation/ReloadRelease.lean) give an increase of 0.045–0.061 in the deficit over the interval that starts with zero central loading. The first return arrives while the depression is still deepening. Applying the [C1 rest calculation](RECOVERY_SCALE.md) here would erase this velocity. A momentary carrier node also leaves kinetic energy. There is no long matter-free interval in this proof.

### C3 · What extends outside the two source sheets

At each site compare the magnitudes of χ in the fresh and previously loaded histories, in that order. This difference equals 19 times the difference of the local clock ratios. [ReloadProfile](LeanDarkMatterDerivation/ReloadProfile.lean) proves the conversion and the exact signed C19 boundary sum. Over a transverse period of the clock magnitudes the two row classes each contribute once per x position. The internal crossings cancel. The net weight is six per row class on each outward side, including the face and all four crossing edges.

[ReloadBounds](LeanDarkMatterDerivation/ReloadBounds.lean) proves a positive contribution on each side of the slab throughout the four readings. [ReloadGradient](LeanDarkMatterDerivation/ReloadGradient.lean) goes one layer farther. On layers 3–5 the contrast at x = 1 is positive and greater than at x = 2, and the contrast at x = −2 is positive and greater than at x = −3, for **each** row class. The carrier is absent beyond the two source sheets on layer 3. It can spread on subsequent layers. The isolated probe row remains free of the carrier throughout the protected domain.

For layer 5 and x = −3 the finite-domain transfer needs d ≥ 8. The statements about the full exterior comparison at all three readings use that sufficient width. The central measurement, two slab boundaries, energy cell and detector need only d ≥ 7. The per-period result covers the interior of large patches. A finite halo claim needs the outer rim as well.

### C4 · What matches, what differs

The fresh history starts on the pair corresponding to layers 2 and 3. Its χ data come from the independently evolved probe-only preparation. Its two Ψ layers match the loaded pair, including the returning carrier. This is a separate initial-value problem. There is no field replacement during either run. The histories have equal material amplitudes and backward differences at the comparison point. Their χ amplitudes, velocities and associated energy can differ. Subsequent Ψ layers need not agree.

[ReloadRead](LeanDarkMatterDerivation/ReloadRead.lean) proves this match and sums all probe currents toward the source across the aperture at (1,1,0). [ReloadLaw](LeanDarkMatterDerivation/ReloadLaw.lean) proves zero direct carrier term in the probe equation. The [energy proof](LeanDarkMatterDerivation/ReloadEnergy.lean) uses the complete native energy with forward kinetic differences, local potential, area bonds and χ spring. At the node the energy is at least 361 on **each** history per source cell. This follows already from the returning carrier's kinetic term.

The [signed detector proof](LeanDarkMatterDerivation/ReloadMeter.lean) includes every reading in the comparison window. The loaded layer-4 inward reading alone outweighs the layer-3 outward reading. Both later readings exceed the control. The control total is negative. No nonnegative factor times that control total can recover its positive energy. This rules out that simple calibration in this short window. It leaves a delayed, time-dependent ordinary response open.

### C5 · Joint decision

The [full static test](LeanDarkMatterDerivation/ReloadSpatial.lean) uses the previously derived weak static coefficient 38 on the signed C19 difference of the absolute clock deficit. It includes the probe. The full loaded estimate minus the full fresh estimate equals the history contrast. This identity keeps the two comparisons separate.

On layer 4 the full loaded static estimate is **below 169**. Full native energy is **at least 220** for the same four sites at x = −1, 0 and y = 0, 1 per transverse period, with all allocated bonds. These inequalities suffice to reject a sustained excess on both inward readings. They are bounds in native units. The conversion assumes weak static balance, which the moving dent has no reason to satisfy.

[ReloadVerdict](LeanDarkMatterDerivation/ReloadVerdict.lean) connects the original free history to the shifted measurements and the energy window. The decisive results are `verdict`, `not_calibrated` and `no_joint`. A net inward probe **phase transfer** is established. A gravitational acceleration, an excess over the full energy, a stable halo and a universal exclusion of the mechanism remain unproved.

## Reproduction

The shared workspace build and compiled declaration audit passed across 200 modules. The audit printed 33 named `Dent.Reload` dependency reports. These use only `propext`, `Classical.choice` and `Quot.sound`.

[ReloadEncode](LeanDarkMatterDerivation/ReloadEncode.lean) proves the exact coefficient identities. [ReloadCheck](LeanDarkMatterDerivation/ReloadCheck.lean) and [ReloadOutside](LeanDarkMatterDerivation/ReloadOutside.lean) check finite polynomial inequalities in the Lean kernel with cleared positive denominators. No sampled trajectories, floating-point calculations or external numerical results are proof inputs. Run `python -X utf8 verify.py --packages=.lake/package-overrides.json` from this repository in the shared workspace.
