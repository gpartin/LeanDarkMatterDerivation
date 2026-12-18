# V2 review · Recalibrating the moving launch

## Decision criteria before calculation

The aim is a positive signed excess over actual regional energy and a sustained inward response of a separate probe beyond ordinary matter, on one free history. No test below assumes that the aim is attainable. Use the [unchanged equations and hashes](FOUNDATIONS.md). Preserve the source, probe-only comparison, 19 sites and layers 2–4 of [Stage 3](COLLECTIVE_MEMORY.md). Use symbolic identities and kernel certificates only. No simulation, change to the launch, fit to the target, dropped signs or borrowing a positive result from a different history.

| Step | Required check | What would invalidate the claim |
|---|---|---|
| 4a. Ordinary reference | Derive the weak rest response in the flat part of this very probe background at R, from a separate infinitesimal uniform calibration wave. Check forward kinetic energy and χ backreaction. | Importing a populated equilibrium, tuning to the dent, calling a homogeneous wave a localized static source. |
| 4b. Spatial inference | Derive the conversion under explicit static balance, then test the signed sum and every constant conversion against all three readings. | Treating static balance as a property of moving fields without proof. |
| 4c. Live source | Keep χ acceleration, spring, well and complex area force. Use the radial response to recover the matter drive. Compare this quantity with the full native energy on both histories. Test whether the clock alone determines that energy. | Confusing force with total energy, losing kinetic energy at a node, or counting an oscillation as evidence of gravity. |
| 5a. Isolation | Check whether the existing probe starts and remains separate from the source and whether its motion has an ordinary-source comparator. | Direct Ψ overlap or comparison only against an empty source. |
| 5b. Joint decision | Require a justified excess and sustained inward transfer relative to an ordinary matched source on the same history. Test necessary conditions first. | Combining separate successes or treating a failed necessary condition as a positive result. |

The lattice evolves Ψ and χ. The internal observation uses the [material records](REGIONAL_ENERGY.md) assuming access to powers and interference. A physical gravity interpretation would additionally need independent calibration, physical sampling, fixed-scale coarse graining and convergence. This is a finite diagnostic. **REPRESENTATION AUDIT INCOMPLETE** for physical gravity.

## Results and failure checks

### 4a. Ordinary reference

The [original static decoder](LeanDarkMatterDerivation/Decoder.lean) was derived by differentiating a weak source family on a populated equilibrium. Its reference clock differs from the clock on the initial layers here. Comparing only normalizations would also miss the acceleration of χ.

[FlatReference](LeanDarkMatterDerivation/FlatReference.lean) uses the initial probe-only layers, including their spatial variations. At zero amplitude the entire reference history equals the control. The separate reference signal is a uniform transverse Ψ component with amplitude a, older phase (1 + i√3)/2 and current phase 1. Its linear centered recurrence at zero gradient fixes the phase cosine at 1/2. Both fields evolve freely. At R the probe vanishes on the current and following layer. The difference includes the same forward kinetic convention as Stage 4 and all allocated bonds.

```
χ_next(R)             = 19 − a²/19
added energy at R     = 361 a² + (5/4) a⁴ + a⁶/722
radial matter drive   = 361 a²
lim added energy / a² = 361     as a → 0
```

This calibrates a local weak rest response. The uniform reference has no spatial gradient. It cannot establish a localized static source solution or a universal mass calibration by itself.

### 4b. Static projection

[SpatialScale](LeanDarkMatterDerivation/SpatialScale.lean) differentiates the actual χ restoring force about 19 along an arbitrary real dent. The flat well contributes zero at first order. With L the unnormalized directed C19 difference, the spring contributes 2L. Under static weak balance with the uniform rest loading, 2L(dent) = 19 times the squared amplitude. The corresponding energy coefficient is therefore 38 per unit of L(dent). This balance is a hypothesis of that conversion.

Applying 38 to the signed regional sum reconstructed from the clock records gives an even smaller result than the old factor between 42 and 43. Every estimate remains positive and below one-sixth of the added energy. The theorem `no_scalar` excludes even an arbitrary constant multiplier that would recover the true energy at all three readings. It does not exclude models that use timing or additional observables.

### 4c. Live response and independent energy check

[LiveScale](LeanDarkMatterDerivation/LiveScale.lean) isolates the radial contribution of both Ψ components to χ at each site. In this transverse configuration let c be the complex χ component and Wᵥ = cv for carrier and probe components v. The second difference includes division by h².

```
Q = −Re{conj(c)[second difference of c + 3(|c|²−361)⁵c/19⁸ + 2Lc]}
  = |c|² Σᵥ |v|² + (2/361) Σᵥ Re{conj(Wᵥ) L(Wᵥ)}
```

The [live readout](LeanDarkMatterDerivation/LiveResult.lean) reconstructs c from the known initial layers and Ψ records. The [kernel bounds](LeanDarkMatterDerivation/LiveBounds.lean) and [energy bounds](LeanDarkMatterDerivation/StageFour.lean) compare source minus control over exactly the same region. Q is normalized by the weak rest reference. A large Q records strong loading of χ. Interpreting Q as energy for a moving wave is the hypothesis under test.

| Layer | Signed regional Q | Added native energy | Result |
|---|---:|---:|---|
| 2 | (−10, 10) | (362.57, 362.58) | Below |
| 3 | (700, 900) | (409.58, 409.59) | Above |
| 4 | (400, 730) | (738.45, 738.46) | Below |

The [adversarial controls](LeanDarkMatterDerivation/Ambiguity.lean) keep the unit current-layer carrier uniform. Its spatial phase current vanishes on every bond at that layer. Older amplitudes ±360/361 give the same older power and spatial interference, the same current fields, the same three χ layers and the same following probe. The local added energies at R lie on opposite sides of Q = 361. These are separate free controls, not substitutions in Stage 3. They show exactly why the radial reading can misclassify energy even without a moving source at that instant.

[TimeRecord](LeanDarkMatterDerivation/TimeRecord.lean) checks one way to resolve this ambiguity. The extra measured intensity ‖Ψₙ + Ψₙ₊₁‖² determines ‖Ψₙ₊₁ − Ψₙ‖² by subtracting it from twice the sum of the two powers. Spatial interference fixes the directed area energies. Together with reconstructed χ, the result equals the imported native energy at every site and layer for both histories. This is a cross-check of energy accounting, distinct from an independent gravity measurement. It assumes access to coherent consecutive samples. No physical apparatus is established here.

### 5. Probe and joint decision

[CalibrationVerdict](LeanDarkMatterDerivation/CalibrationVerdict.lean) proves that the one high reading coincides with a nonzero direct term −|p|²u in the probe acceleration at O. Carrier and probe overlap at both launch and rebound. The existing full cut gives outward then inward phase transfer and a net gain against the probe alone. A signal with a direct contribution cannot certify an isolated external probe by this test. The sign of that contribution alone does not explain the entire motion.

* `no_joint_reading` excludes an excess with vanishing central contact under either tested conversion for every selected reading.
* `no_sustained_excess` excludes even two successive high readings of the live conversion.
* `verdict` ties the comparisons, overlap and probe signs to the free Stage 3 histories. The matched ordinary-matter attraction claim remains open. The proof does not restrict other preparations or later readings.

## Remaining route to a positive V2 witness

1. **Qualify the measurement first.** Derive a common ordinary-source response using the same evolving background, probe and observation window. Include temporal information. Require an independent gravitational observable and a control with matching ordinary energy and geometry. Reject a rule that reports an unexplained surplus on ordinary controls.
2. **Prove separation before an expensive energy calculation.** A new candidate needs an external probe whose direct carrier term vanishes throughout the selected measurement window. Verify that the χ disturbance reaches that probe. Reprove the finite memory and transport conditions for the same preparation. The present launch fails separation.
3. **Test the joint claim.** Keep all signed boundary terms and compare the inferred amount against the independently reconstructed energy. Require sustained excess inward transfer against the matched ordinary source on that same window. A probe-only comparison cannot discharge this obligation. If either comparison fails, record the negative result.

Run `python verify.py` with the pinned dependencies to build and audit the Lean results. The shared local checkout uses `python verify.py --packages=.lake/package-overrides.json`.
