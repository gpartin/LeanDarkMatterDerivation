# V2 · Changing backgrounds and finite sources

[Merged LeanPool results and local verification](V2_SUBMISSION_REVIEW.md) · [Governing equations](FOUNDATIONS.md)

## Design review

Use the [v40.5 equations and hashes](FOUNDATIONS.md). The target is sustained apparent extra gravitating matter with independent inward probe transfer. First derive an operational live response from substrate measurements. Require the same conversion to work on ordinary controls. Test the response against the complete native energy with the actual temporal and spatial boundary terms. Test finite initial support, including the rim, without presupposing a positive sign. Preserve the earlier reloading history and its control.

Use exact identities, finite sums and the Lean kernel only. No simulated trajectories, fitted multiplier, change of action, prescribed later source, hidden χ data in a material record, omitted kinetic energy or splicing of witnesses. Access to coherent local samples is a measurement assumption. The measured radial source, a clock gradient, signed probe transfer and gravitational mass have different meanings. Site and layer labels are external diagnostics. **REPRESENTATION AUDIT INCOMPLETE** for physical gravity.

## What an observer can recover

Work in the existing transverse sector of the two complex three-vectors. The two Ψ amplitudes are p and u. The third χ component c is live and can be complex. Relative phase matters. Let x, y, z denote three consecutive local samples of Ψ. With h = 1/19 the required data are their three intensities and two intensities of sums of consecutive samples. For a coherent record set

```text
P(y)   = ‖y‖²
D(x,y) = (‖x+y‖² − P(x) − P(y))/2
Q      = [2P(y) − D(x,y) − D(y,z)]/h² − P(y)².
```

[DynamicClock](LeanDarkMatterDerivation/DynamicClock.lean) proves that Q equals both the radial matter loading and the response reconstructed from three χ layers and the current neighborhood. For Lf = Σ w(fᵢ − fⱼ) the latter expression is

```text
−Re{conj(c) [(c_next − 2c + c_prev)/h² + 3(|c|² − 361)⁵ c/19⁸ + 2Lc]}.
```

This uses the actual Ψ acceleration and [live χ identity](LeanDarkMatterDerivation/LiveScale.lean). The observer can infer Q without reading hidden χ components. The sum intensities require local coherent interference or equivalent calibrated records. A clock magnitude by itself does not give those records. The [weak flat rest calibration](V2_CALIBRATION.md) motivates comparing Q to energy. A transient measurement of Q does not automatically have that interpretation. A gravity measurement would also need the independent response of material probes and a validated conversion on ordinary sources.

## Exact signed accounting

[DynamicLedger](LeanDarkMatterDerivation/DynamicLedger.lean) uses the existing forward-interval energy H, including the complete directed area and spring energies assigned to the site. For each three-layer sample write

```text
F(x,y) = [P(y) − D(x,y)]/(2h²)
B      = L(|c p|² + |c u|²)/722
R      = |c_next − c|²/(2h²) + (|c|² − 361)⁶/(4·19⁸)
         + Σ w |cᵢ − cⱼ|²/2 + 3P(y)²/4
Q − H  = F(x,y) − F(y,z) + B − R.
```

R is nonnegative. F is signed, can be obtained from the same material records, and measures a change in wave amplitude. It is not a separate store of energy. B accounts for the allocation of bonds across the measurement boundary. A local surplus can come from either term. No separate conservation of the discrete forward-interval energy is needed.

For a compact initial patch [DynamicFinite](LeanDarkMatterDerivation/DynamicFinite.lean) proves finite propagation for both complex material components and χ. For initial support in an origin-centered cube of radius k and a window of N readings, use a fixed origin-centered box of radius at least k + N + 1. It includes the full domain of influence and a quiet outer rim throughout the window. All internal oriented terms pair off. The crossing terms vanish at that outer boundary. After summing over the box and every sample of the interval,

```text
Σ(Q − H) > 0    iff    Σ_space F_start − Σ_space F_end > Σ R.
```

The boundary lemmas in [DynamicLedger](LeanDarkMatterDerivation/DynamicLedger.lean) require less than a quiet rim. For a single complex field, equal squared magnitudes at the ends of every outgoing bond suffice for the signed intensity transfer to vanish. Their phases may differ. For B, it suffices that both material components vanish at both ends of each outgoing bond. This places no restriction on χ there. The free propagation argument supplies these conditions for the chosen box. Neither result removes the substrate spring energy from R.

An equal or larger ending F excludes a positive accumulated surplus. The restriction to a complete box matters. A smaller aperture can have a nonzero boundary contribution. The result covers any finite duration without evaluating the intermediate trajectory.

## Can a surplus persist?

[DynamicPersistence](LeanDarkMatterDerivation/DynamicPersistence.lean) removes the need to assume a cycle or bounded fields. Enlarge the box with the support so each comparison includes the entire rim. Write Fₙ for the summed endpoint term and Pₙ for the total nonnegative Ψ intensity. The extension to a larger box leaves each of those sums unchanged once its omitted sites contribute zero.

* The total excess at the next reading is at most Fₙ − Fₙ₊₁.
* The difference Pₙ₊₁ − Pₙ is at most 4h² Fₙ by the nonnegativity of squared Ψ increments.
* If the excess stayed above any fixed positive threshold from some time onward, Fₙ would eventually be bounded above by a strictly negative constant. The second inequality would then force Pₙ below zero.

Thus for **every** finite initial patch in this sector, every positive threshold and every proposed starting time, there exists a later or equal reading below that threshold. This does not exclude a long finite episode, a positive signal that tends to zero, localized excess compensated elsewhere, external inflow, or a different gravitational readout. It gives no age in physical units.

## A transient surplus including the rim

[DynamicPulse](LeanDarkMatterDerivation/DynamicPulse.lean) supplies a separate analytic control. Start with flat χ on both layers, a unit Ψ pulse at the center on the current layer and no second material component. Choose the older Ψ by reversing the centered step so the following amplitude is t times the pulse. This fixes the launch velocity. There is no intervention after launch.

The inferred radial source is the same at every site in the two preparations, with 409 at the center and zero elsewhere. In every origin-centered box of half-width at least one, including all the initially affected bonds, Lean proves

```text
Σ(Q − H) = 409/2 − (361/2)(t−1)² − 409²/(2·361²) − 1/4.
```

| Prepared return t | ΣQ | ΣH, rounded | Signed excess, rounded |
|---|---:|---:|---:|
| 0 | 409 | 385.892 | +23.108 |
| −1 | 409 | 927.392 | −518.392 |

The identical loading can lie on either side of the full energy even with every compensating location included. This example demonstrates a single-reading inference error. It has no independent probe. Its positive sign cannot be combined with a different preparation's inward transfer.

## Same-history test with the isolated probe

The [observer proof](LeanDarkMatterDerivation/DynamicObserver.lean) assumes free evolution with the live χ component c = 19 at every site on the first two layers. The material amplitudes may vary across both layers. At each subsequent layer material intensities and two quadratures of neighboring interference recover the complex χ response by induction. At a sensor with zero carrier the material coherence determines the signed probe flux, including every crossing edge. One additional temporal sum intensity recovers the kinetic term for the independent [energy ledger](LeanDarkMatterDerivation/TimeRecord.lean). These are exact reconstruction statements under the specified sample access. They do not supply a physical instrument, timing standard or ruler.

The [same reloading configuration](RELOADING.md) gives a positive four-reading sum of inward phase transfer. At original layer 4, the first of the two later inward readings, the [live estimate](LeanDarkMatterDerivation/DynamicCompare.lean) **undercounts** the forward-interval energy on both the prior-loaded history and the matched fresh history. The comparison uses both row classes on both source sheets. [DynamicTest](LeanDarkMatterDerivation/DynamicTest.lean) proves the bound from positive energy terms and exact field coefficients. No deposited energy or outward probe reading is omitted.

The [combined result](LeanDarkMatterDerivation/DynamicVerdict.lean) ties the loaded source directly to its original launch and recovered energy records. The two inward readings cannot both show a surplus using Q. The live source passes the field reconstruction check but fails as a universal energy calibration. The next physical question is whether a **different independently calibrated measurement of material acceleration** demonstrates excess on one sustained, isolated history. The current proof resolves a mathematical inference question. It leaves that physical question open.
