# C1 · Recovery versus size

## Design review before proving the comparison

The finish line is a comparison of first half-recovery times on solutions of the [v40.5 equations](FOUNDATIONS.md). Fix depth, shape, initial velocity, exterior value, time convention and measurement site. Vary only the half-width. Use a cubic plateau with χ in one fixed complex component, zero Ψ and equal previous and current layers. Both fields remain governed by the full free update. Prove the restriction, finite domain of dependence and threshold inequalities from that update. Do not remove the radial well or χ spring, hold any field, discard returning signals, fit a rate or use simulated samples.

This is a prepared release test. The local clock ratio tracks χ magnitude. Update counts and widths are external lattice diagnostics. There is no claim of physical elapsed years, a realized detector, permanent settling, formation from matter or gravitational attraction. **REPRESENTATION AUDIT INCOMPLETE** for physical gravity.

## Verdict

**Width can delay central recovery. At any fixed depth in this family the delay eventually saturates.** The surrounding higher χ pulls on the edge of the depression through the C19 spring. A wider flat interior delays that influence. Meanwhile the local potential acts everywhere inside from the first update. For a sufficiently wide region the center reaches half recovery before the edge can reach it.

| Initial central χ | Depth d | One site | Sufficient half-width R for the stated wide result | First half-recovery in the wide region |
|---|---:|---:|---:|---:|
| 18 | 1 | 3 updates | 245 | 36–245 updates |
| 18.9 | 0.1 | 3 updates | 24,495 | 3,606–24,495 updates |

These are rigorous bounds. The sufficient widths need not be minimal. Even at R = 35 in the first example and R = 3,605 in the second, the center retains more than half its original deficit through that many updates. No numerical evolution was sampled.

## What the comparison holds fixed

On the infinite cubic lattice take the sites with all three coordinates between −R and R, inclusive. The side length is 2R+1 sites. On both prepared layers take Ψ = 0 and χ = (0, 0, 19−d) inside, with χ = (0, 0, 19) outside. Here 0 < d < 19. Equal layers mean zero backward velocity. The update interval is h = 1/19. Count n updates from the second prepared layer, so the Lean history index is n+1.

The readout is the central clock ratio ‖χ‖/19. Half-recovery means the **first** n at which this ratio is at least (19−d/2)/19. Later rebound remains possible. The comparison uses the local ratio as a diagnostic of the field. Inferring gravity requires additional material measurements.

## Derivation from the locked equations

All theorem names below are in `Dent.Recovery`. The [framework record](FOUNDATIONS.md) gives the full coupled equations and hashes.

1. [RecoveryLaw](LeanDarkMatterDerivation/RecoveryLaw.lean) proves `reduction`, `history_eq`, `free` and `clock_eq` using the existing coupled update. In this preparation Ψ stays zero under its own equation. Write z for the signed deficit of the real third χ component. The exact recurrence on this family is

   ```text
   P(z) = 3(19−z)[z(38−z)]⁵ / 19¹⁰
   zᵢ(n+1) = (674/361) zᵢ(n) − zᵢ(n−1)
              + (2/361) Σⱼ wⱼ zᵢ₊ⱼ(n) − P(zᵢ(n)).
   ```

   The six face weights are 2 and the twelve edge weights are 1. The sum is 24. Flat neighbors give the interior recurrence z(n+1) = 2z(n) − z(n−1) − P(z(n)).

2. [RecoveryBulk](LeanDarkMatterDerivation/RecoveryBulk.lean) proves `cone` and `center` by induction. The interior recurrence is exact at the center through update R. [RecoveryFront](LeanDarkMatterDerivation/RecoveryFront.lean) proves `first_signal` and `sharp`. For half-widths R and R+1 the first difference in central signed deficit occurs at update R+1. The smaller cube then has the smaller signed deficit. A single face path gives a positive difference of at least d(4/361)^(R+1). This need not be a large effect.

3. [RecoverySmall](LeanDarkMatterDerivation/RecoverySmall.lean) and [RecoveryWide](LeanDarkMatterDerivation/RecoveryWide.lean) prove `single` and `early` for 0 < d ≤ 1. The one-site case crosses at update 3. Every R ≥ 1 remains below the clock threshold through update 3. These comparisons include the live neighbors.

4. [RecoveryTime](LeanDarkMatterDerivation/RecoveryTime.lean) proves `onset`, `bounds`, `saturation` and `ceiling`. Until the interior crosses, d/2 < z ≤ d. This bounds P(z) below by 3(19−d)[(d/2)(38−d)]⁵/19¹⁰ and above by 3·19·(38d)⁵/19¹⁰. Summing the acceleration twice from equal layers gives cumulative recovery bounds with multiplier n(n+1)/2. The positive lower bound gives a finite first crossing T(d). Every R ≥ T(d) shares that exact crossing time, for all 0 < d < 19.

5. [RecoveryRate](LeanDarkMatterDerivation/RecoveryRate.lean) proves `band`, `window`, `one_unit` and `tenth_unit`. For 0 < d ≤ 1 the restoring increment before crossing lies between d⁵/60000 and d⁵/1300. Hence T(T+1)d⁴ ≥ 1300 and j(j+1)d⁴ < 60000 for every j < T. Taking j = T−1 gives the inverse-square dependence on depth up to fixed factors in a sufficiently broad region. The bounds give the table without fitting a coefficient.

6. [RecoveryResult](LeanDarkMatterDerivation/RecoveryResult.lean) assembles `verdict`, `unique` and `equal_neighbors`. Strict increase at every width is false. The proof leaves the ordering of intermediate widths open.

7. [RecoveryExterior](LeanDarkMatterDerivation/RecoveryExterior.lean) proves `domain`, `unaffected` and `external_half`. In the existing `Duo` sector the two transverse complex Ψ components and third complex χ component may have arbitrary exterior data on both layers. Agreement on the prepared core suffices to preserve the central reading through R updates, including the crossing when R ≥ T(d). Interior matter or a nonzero initial interior velocity would require a separate bound.

## Verification and handoff

The project verifier passed with 186 audited modules. The named recovery theorems use only the standard Lean foundations `propext`, `Classical.choice` and `Quot.sound`. To reproduce in the shared workspace run `python -X utf8 verify.py --packages=.lake/package-overrides.json`.

For [C2](V2_STAGES.md), prove what distributed moving matter actually leaves on two successive layers. A shallow depression might already be moving upward quickly when the matter exits. Compare its recovery and subsequent loading on that same free history before drawing any conclusion about accumulated memory.
