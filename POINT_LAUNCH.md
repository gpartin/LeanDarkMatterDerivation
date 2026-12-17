# Stage 2 · A single-site launch

[Overview](README.md) · [Stages](STAGES.md) · [v40.5 equations and source hashes](FOUNDATIONS.md) · [Main theorem](LeanDarkMatterDerivation/PointResult.lean) · [Finite-horizon bound](LeanDarkMatterDerivation/Tail.lean)

## What survives the passage?

The leading edge passes the immediate neighborhood. A central χ dent persists and deepens. **The center also retains over 98% of the original phase charge at both readings.** This example fails the test for a cleared wake. Phase charge is the signed transport quantity from [the local balance law](LeanDarkMatterDerivation/Flow.lean). Its percentage does not measure the fraction of mass or energy left behind.

## Design review

The previous [three-axis preparation](STAGE2_SIGNAL.md) had initial activity beyond the observation region and a deeper outer dent. The new test starts with a single occupied site, uniform χ and no incoming exterior data. Require a moving support front, actual outward phase transfer, and a positive central deficit greater than the deficit at every other site at two successive readings behind that front. Check the two-layer Ψ load independently. An advancing front alone cannot establish clearance. No applied force, prescribed χ profile, normalization, reset, simulated history or galaxy data enter. All statements below concern this single history.

## Launch and exact front

Let O be the origin, let t > 0 be launch amplitude and let n label the committed layer. In the invariant transverse sector of [Base](LeanDarkMatterDerivation/Base.lean), χ has component 19 on both initial layers at every site. All Ψ components vanish except the first at O.

```text
p₀(O) = t (313/361 − i)
p₁(O) = t
h = 1/19
```

The coefficient 313/361 = 1 − 2·24/361 cancels the weak real part of the next central Ψ sample. The imaginary part carries phase charge. This is a prepared pulse. The action and update are unchanged. The comparison at t = 0 is the uniform equilibrium.

[Front](LeanDarkMatterDerivation/Front.lean) proves a finite support cone at all amplitudes and times on the infinite C19 lattice. At layer n+1 nothing outside the box of radius n has changed. On the edge diagonal the first possible arrival is exact.

```text
pₙ₊₁(n,n,0) = t (2/361)ⁿ
cₙ₊₁(n,n,0) = 19
```

Only one preceding site lies inside the previous support box. Its C19 bond has weight one. This gives the formula by induction. The leading amplitude decreases rapidly. This is a support speed in lattice coordinates, with no claim about the speed of the packet peak or physical units.

## Reading the same history

Write Q = t² for initial phase charge, Dₙ = 361 − ‖χₙ‖² and Lₙ = |pₙ|² + |pₙ₊₁ − pₙ|²/h². For every sufficiently small positive t, Lean proves positive net flux out of O on layer 2. All 18 neighbors have positive phase charge on layers 2–3 and positive deficit on layer 3. The site (2,2,0) has positive charge on layers 3–4. The leading edge reaches (3,3,0) on layer 4.

| Quantity in native units | Layer 3 | Layer 4 |
|---|---:|---:|
| Dₙ(O)/Q | (6, 7) | (12, 16) |
| Dₙ(j)/Q for every j ≠ O | < 0.03 | < 0.2 |
| Central phase charge / Q | > 0.99 | > 0.98 |
| Central two-layer load | > 2 D₃(O) | > 2 D₄(O) |

The deficit bounds use [Contrast](LeanDarkMatterDerivation/Contrast.lean) and [Residue](LeanDarkMatterDerivation/Residue.lean). The combined result exports the common factor of 60 on the spatial contrast and a common 98% lower bound on charge. The [load inequality](LeanDarkMatterDerivation/Tag.lean) follows by completing squares. In native units Lₙ is at least 38 times the signed phase charge. The last reading includes layer 5. A small instantaneous amplitude would not suffice for clearance.

The inequalities follow from [C19 weighted sums](LeanDarkMatterDerivation/Kernel.lean) and [exact weak coefficients](LeanDarkMatterDerivation/Impulse.lean). The exact substitution Ψ = t p and χ = 19 + t² d retains the nonlinear terms. At t = 0 the transformed variables give coefficients. Continuity transfers strict inequalities simultaneously to finite positive t on the finite dependency region. The support proof handles the rest of the infinite lattice. No particular amplitude threshold is claimed.

## Why lowering the launch strength alone cannot clear the center

[Parity](LeanDarkMatterDerivation/Parity.lean) proves that both leading Ψ quadratures are rational with odd denominator. In the leading phase-charge balance the neighbor contribution has an explicit factor of two. The central charge coefficient starts at one and always has the form 1 + 2z with z of odd denominator. It therefore cannot vanish at any fixed layer. This arithmetic argument concerns a coefficient. It gives no uniform lower bound on its magnitude.

[Tail](LeanDarkMatterDerivation/Tail.lean) proves the resulting statement for the exact nonlinear fields. For **each finite horizon H**, there is a finite K > 0 such that for all sufficiently weak positive launches and every n ≤ H,

```text
|Dₙ(O)| + t² < K Lₙ(O).
```

Within a fixed window, weakening the launch alone cannot make the central load arbitrarily small relative to a positive dent. Both K and the amplitude window may depend on H. This leaves open small practical residuals at late times, a delay growing with weakening amplitude, and other initial profiles. The 98% estimate applies only to the two early readings.

## Physical boundary

The lattice evolves complex Ψ and χ. D compares the magnitude of χ with the uniform reference. The site positions and layers are external diagnostic coordinates. A substrate observer would still need clocks, a protocol to compare them and an independent calibration against the remaining and displaced source. No inference of an extended mass distribution or continuum gravity follows from this comparison.

The next discriminating test is a finite-width packet with an outward phase gradient. Require the same launch to give both a central maximum and small residual two-layer load. The quiet outer-heavy preparation and the center-heavy loaded preparation cannot be combined as one example.
