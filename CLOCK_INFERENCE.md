# Stage 3 · What a χ dent tells a clock observer

[Overview](README.md) · [Stages](STAGES.md) · [Action, hashes and dependencies](FOUNDATIONS.md) · [Combined theorem](LeanDarkMatterDerivation/Intensity.lean)

## Answer

**A residual dent can cause a local overestimate under the ordinary static calibration. A dent alone does not determine the sign of the error.** The exact same clock record gives an underestimate for a different phase preparation. In this example the apparent central source is balanced by its surrounding shell. The calculation does not produce net extra gravitating matter at a distance.

## Design review

The question concerns an inference made from clock readings. Compare this inference with the present source on the **same** history, even while activity remains. Use the pinned gravity library's clock, C19 kernel and independent energy allocation. Require an initially unmarked χ, earlier Ψ loading, a residual clock dent, an independent two-layer measurement, a sign control and a spatial sum. Never prescribe a dent or excess, suppress the spring, reset a field, drive the launch after initialization, or feed simulated trajectories into the proof.

There are three different levels of interpretation.

- **Stored fields.** Two native complex three-vectors and their time companions obey the v40.5 action. The proof uses an aligned subspace and verifies the equations against unrestricted variations. The area vanishes by alignment. The χ spring and both local forces remain active.
- **Available readings.** The gravity library assigns C = ‖χ‖/19. The moving material Ψ field gives this quantity locally through intensity and kinetic observations. The local temporal comparison agrees with the center-to-neighbor ratio in this preparation. The full spatial sum is a mathematical check.
- **Inference.** The observer applies an equilibrium first-order calibration to a changing signal. The independent comparison is native source energy above the control on the central site. This quantity includes field motion. It is neither a measured galaxy mass nor a count of matter particles. The sole continuum interpretation used here belongs to the original ordinary-source theorem.

## Where 1/r enters

The calculation imports [LeanGravityDerivation at dc0c63d](https://github.com/gpartin/LeanGravityDerivation/tree/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d). Theorems `measured_body` and `measured_point_response` derive an ordinary fractional clock response from measured source energy on the populated rotating family. At large distance the point response has coefficient M/(4π·12D). At neighboring sites the correct inverse uses the finite C19 operator. For the library constants R and D, and measured fractional deficits d,

```text
R = 7565233/500000
D = R² + 3 bath / 2
dᵢ = 1 − Cᵢ / (R/19)
estimateᵢ = 12 D Σₙ (wₙ / 6) (dᵢ − dᵢ₊ₙ)
```

[Decoder](LeanDarkMatterDerivation/Decoder.lean) proves this inverse recovers the energy variation on every bounded decaying profile allowed by the gravity theorem. [Match](LeanDarkMatterDerivation/Match.lean) checks equality of the unperturbed energy and rescales the ordinary source to the independently measured **central energy slope**. The recovered ordinary central slope and distant coefficient share that normalization. This calibration does not assume the transient has an equilibrium field or that all of its energy sits at the center.

## How the launch is prepared

[Aligned](LeanDarkMatterDerivation/Aligned.lean) and [Kick](LeanDarkMatterDerivation/Kick.lean) construct a new history on the gravity background. The previous vacuum launches play no part in this example. Write P = √bath and let z and u be the reference χ and Ψ phase steps. The two committed χ layers are R conjugate(z) and R everywhere. The Ψ component at the center on layer 1 is

```text
p₁ = P [1 + s + i q s Im(u)]
p₀ = [2 − h²(R² + |p₁|²)] p₁ − P u
h = 1/19
```

Use s = 0 away from the center. These initial data deliberately arrange for Ψ to return to P u on layer 2 everywhere. That return is prepared and does not establish spontaneous departure or spatial transport. Its time companion can still differ. The χ response is a consequence of the action.

```text
x = h² bath [(1+s)² + q² s² Im(u)² − 1]
χ₂(O) = R (z − x)
d₂(O) = 1 − √(1 − 2 Re(z) x + x²)
```

Every other clock is at its reference reading at this layer. The initial phase choices q = +5 and −5 were selected to exhibit opposite outcomes, with a common dent since x depends only on q². They are examples of initial data, with no adjustment to the force law. The phase parameter is free. No prevalence or preferred value follows.

## Independent measurement and error sign

[Meter](LeanDarkMatterDerivation/Meter.lean) expands the library's `nativeEnergy` on layers 2 and 3. This includes both kinetic terms, the onsite interaction, the sixth-power well, the vanishing area contribution and the nonzero incident spring energy. [Rates](LeanDarkMatterDerivation/Rates.lean) and [Response](LeanDarkMatterDerivation/Response.lean) differentiate the actual source and the independent clock estimate. Lean proves the following strict intervals in native units per unit of s at zero.

| Reading | q = +5 | q = −5 |
|---|---:|---:|
| Central clock estimate slope | (4900, 5000) | (4900, 5000) |
| Measured central energy slope | (1900, 2100) | (29000, 31000) |

[Excess](LeanDarkMatterDerivation/Excess.lean) transfers those margins to the actual nonlinear fields for all sufficiently small positive s. If ΔE measures the increase over the control, then

```text
0 < 2 ΔE(+5) < estimate(O) < ΔE(−5).
```

The clock fields agree at **every** site on layer 2. The different kinetic contributions explain why a single clock snapshot cannot uniquely determine the source. The proof supplies no numerical upper threshold for s. The finite-amplitude comparison uses the stated linear estimator, whose calibration on ordinary matter is first order.

## Check beyond the center

[Compensation](LeanDarkMatterDerivation/Compensation.lean) proves each neighbor receives an estimate of −wₙ/24 times the central estimate. The rest of the lattice has zero estimate. Since the weights sum to 24, the total is exactly zero. Negative reconstructed values here are a warning about applying a static inverse to a transient. They do not establish negative physical matter.

[Exterior](LeanDarkMatterDerivation/Exterior.lean) also proves a finite-support result. Local differences on two initial layers remain confined to a finite set at each fixed finite update in these sectors. The resulting extra distant 1/r clock coefficient is zero at each such time, including for the earlier single-site launch. Taking distance to infinity at fixed time can move outside the signal's reach. This says nothing about observers inside an expanding signal front, a sustained source, or limits in which travel time increases with distance.

The measured excess is a local, one-epoch result under an explicit clock rule. The next section states the local sampling assumptions. A positive local estimate by itself cannot establish a halo.


## How a material observer obtains the two numbers

Use three consecutive values a, b, c of the local aligned Ψ component. Let A, B, C denote their squared magnitudes and let L = |b−a|², R = |c−b|². L and R are the squared changes entering material kinetic energy, with the known timestep factor removed. Here B is the middle intensity, unrelated to the kinetic normalization. The centered equation gives the reading at b when B > 0.

```text
Re(a/b) = (A+B−L)/(2B)
Re(c/b) = (C+B−R)/(2B)
clock(b) = sqrt(2 − Re(a/b) − Re(c/b) − h² B)
         = h ‖χ(b)‖ = ‖χ(b)‖/19
```

The last equality uses the prepared timestep h = 1/19. The theorem `scalar_read` requires no reference population or absolute phase. In the prepared family, `scalar_estimate` agrees with the ratio report for every real phase parameter q and every s ≥ 0. The original opposite signs are exhibited at q = 5 and q = −5 for sufficiently small positive s. The squared increments carry information that intensity alone would discard. Apply it to layers 0–2 and 1–3. The observer can report on layer 3, after the final increment is available. The measured clock values refer to layers 1 and 2. Their ratio is dimensionless.

At the loaded site, the layer-1 reference equals every layer-2 neighbor clock. Thus the estimate there is 48 D times one minus the ratio of the second reading to the first. The factor comes from 12 D times the normalized weight sum 24/6. A site can identify the event by a fall in Ψ intensity from layer 1 to 2 within this window. The general spatial inverse still needs neighbor data.

An alternative uses the three complex ratios a/b, b/c, d/c from four samples. It assumes the layer-2 intensity is the known reference population, proved by `second_population`. A common nonzero gain and phase cancel. The two reports agree exactly. The proved error neighborhood applies to complex samples in this ratio method. It does not cover independently noisy kinetic readings, unknown window shifts, or calibration drift.

The gravity clock measures a normalized magnitude. A positive signed area between consecutive Ψ samples ensures a running reference. It does not equate that area's angular speed with the inferred magnitude. The gravity library's `common_chi_phase_step` illustrates why this distinction matters.

## Launch and timing sensitivity

[ClockTolerance](LeanDarkMatterDerivation/ClockTolerance.lean) compares the four-sample report with the change in actual native energy at the same site and on the same history. For fixed launch parameter q let m(q) be the derivative of that energy with respect to launch strength s at zero. Let I denote the clock estimate’s derivative. Lean proves

```text
K = (m(-5) - m(5)) / 10 > 0
m(q) = m(0) - K q
q* = (m(0) - I) / K,     3 < q* < 5
slope of report minus energy change = K (q - q*)
```

These constants come from the existing analytic derivatives. The difference between opposite launches enters through the kinetic term. The report overestimates the change for fixed q above q* and underestimates it below q*, for sufficiently small positive s. At q* the first derivative is inconclusive.

If the two inferred periods have fractional errors u and v, the change in the report R is exactly (48 D − R)(v − u)/(1 + v). Common errors cancel. The sign above is preserved when both absolute errors are at most |K (q − q*)| s / (384 D) for sufficiently small positive s at fixed q ≠ q*. `Timing.opposite` gives a shared positive coefficient for the original two launches. This guarantees the sign of the bias. The stronger factor-of-two margin in the ideal example has a separate noise hypothesis.

The perturbation acts on the measured periods after clock reconstruction. Raw sample jitter, a shifted acquisition window, independent kinetic-meter errors, other layers and far-field attraction have separate requirements.
