# Earlier transport and clearance controls

[Current plan](STAGES.md) · [Overview](README.md)

These earlier field-level results are preserved as controls. The active test counts any remaining source energy.

## 1. Matter passes and produces a dent

**Question.** Can a concentration carried by Ψ depress χ and then leave the affected region under the two native equations?

**1.1 · Proved for two preparations · Initial response.** On the gravity reference, `bath_step` checks the full χ row at the excited site against every complex direction. `bath_change` and `bath_dent` prove the norm result in [Foundations](FOUNDATIONS.md#first-calculation) including the transverse response. This is a one-step statement. The separate compact passage uses the uniform vacuum reference, whose free evolution is proved by `control_free`. Both of its initial χ layers are identical to the control everywhere.

**1.2 · Proved for a field current · Physical interpretation open.** Use the invariant transverse sector Ψ = p e₁, χ = c e₃. The proof of `native_step` tests arbitrary Ψ and χ variations, including directions outside the sector. `free` supplies all future layers on the infinite lattice. `massive_row` and `rest_mass` identify the nonzero linear Ψ restoring coefficient at χ = 19. The transport tag is an exact phase charge. With A = cp and the common factor 1/h omitted, the balance reads

```text
Qₙ(i) = Im(conj(pₙ(i)) pₙ₊₁(i))
Jₙ(i,d) = (2h²/361) w_d Im(conj(Aₙ(i+d)) Aₙ(i))
Qₙ₋₁(i) − Qₙ(i) = Σ_d Jₙ(i,d)
```

`balance` and `reverse_flux` prove local conservation and opposite endpoint signs even with live, nonuniform χ. For h = 1/19, O the origin and R its +x neighbor, the initial data are

| Field | O | R | Elsewhere |
|---|---|---|---|
| c₀, c₁ | 19 | 19 | 19 |
| p₁ | 1 | −i | 0 |
| p₀, bare | (312 − 4i)/361 | −312i/361 | 0 |

R is already excited at layer 1. It initially has zero phase charge. Exactly 4/361 moves from O to R with zero flux on all other bonds leaving O. At layer 2, p₂(O) = 0 and χ at O has component 19 − 409/6859 − 4i/6859. This proves charge transfer. It does not identify this charge with electric charge, transported rest mass or all the energy in the packet.

**1.3 · Immediate clearance fails for the original pulse family.** Track the independent onsite indicator Lₙ = |pₙ|² + |pₙ₊₁ − pₙ|²/h². The second term catches a node with nonzero motion. `two_site_passage` and `bare_rebound` show that the bare pulse comes back with |p₃(O)| > 49/50. For a second preparation `launch` changes p₀ only on the 17 other neighbors to −(2/361) lap(p₁) − B. Here B is the local argument `launchBias`, unrelated to the action normalization. It is chosen analytically to cancel p₃(O) via `return_formula`. No later layer is edited. `passage_creates_dent` gives L₂(O) = 0 and a strictly deeper dent at layer 3. This cancellation is deliberately prepared. The χ depression and the charge transfer also occur without it.

**Countercheck.** `occupied_shell` proves all 17 auxiliary neighbors then have |p₂| > 7. For any member of the launch family, let Eₙ be the local `Stage2.nativeEnergy` using layers n, n+1 and Lᵦ the directed area energy at O on layer 2. `energy_split` retains the spring, sixth-power well, kinetic terms and area bonds. `rebound_tradeoff` gives, for every real u ≥ 0,

```text
6859 u (1 − |p₃(O)|) ≤ 722 Lᵦ + 24 u².
```

This follows from the centered return equation and the nonnegativity of each weighted square (|A| − u)². The test values 107 and 143 enter only the inequality. `no_quiet_exit` proves that either |p₃(O)| > 1/4 or Lᵦ > E₁. For exact clearance `clearance_increases_energy` proves E₁ < 375 and E₂ ≥ Lᵦ > 678. The numbers are local readings in lattice units, with no claim of global energy creation or of a mass conversion. `interior` explains why clearing a whole neighborhood immediately is still harder. Two empty layers at a site and emptiness of all its neighbors on the first of those layers force zero Ψ there one layer earlier.

**1.4 · Later clearance proved for a weak field current · Physical interpretation open.** [Memory after departure](LATER_DEPARTURE.md) gives the construction, the two force contributions and the audit boundary. It uses a wider compact initial preparation. The original two-site launch is a separate result.

Theorem `Dent.Late.memory_after_departure` compares one freely evolved history across a 5-by-5 central patch with increased phase charge on two outer patches. At layers 4 and 5 the local Ψ load and all incident bond energies can be arbitrarily small relative to the χ squared-norm deficit in native units, with amplitude depending on the requested separation. The original local Ψ forcing accounts for the remaining signed local component to arbitrarily small relative error. Most of the full inward projection comes from past and current bond forces. The theorem addresses a prepared current. It does not prove departure of a self-bound particle or sustained clearance.
