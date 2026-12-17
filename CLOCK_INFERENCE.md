# Stage 3 · What a χ dent tells a clock observer

[Overview](README.md) · [Stages](STAGES.md) · [Action, hashes and dependencies](FOUNDATIONS.md) · [Combined theorem](LeanDarkMatterDerivation/Match.lean)

## Answer

**A residual dent can cause a local overestimate under the ordinary static calibration. A dent alone does not determine the sign of the error.** The exact same clock record gives an underestimate for a different phase preparation. In this example the apparent central source is balanced by its surrounding shell. The calculation does not produce net extra gravitating matter at a distance.

## Design review

The question concerns an inference made from clock readings. Compare this inference with the present source on the **same** history, even while activity remains. Use the pinned gravity library's clock, C19 kernel and independent energy allocation. Require an initially unmarked χ, earlier Ψ loading, a residual clock dent, an independent two-layer measurement, a sign control and a spatial sum. Never prescribe a dent or excess, suppress the spring, reset a field, drive the launch after initialization, or feed simulated trajectories into the proof.

There are three different levels of interpretation.

- **Stored fields.** Two native complex three-vectors and their time companions obey the v40.5 action. The proof uses an aligned subspace and verifies the equations against unrestricted variations. The area vanishes by alignment. The χ spring and both local forces remain active.
- **Available readings.** The gravity library assigns a clock value C = ‖χ‖/19. The central comparison uses the ratio to a neighbor in the same history. A synchronized set of readings and access to the C19 neighborhood are assumed. No physical clock hardware or communication protocol has been proved on this transient.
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

The measured excess is a local, one-epoch result under an explicit clock rule. An actual observer interpretation still requires a material sampling and timing protocol that preserves the sign. A positive local estimate by itself cannot establish a halo.
