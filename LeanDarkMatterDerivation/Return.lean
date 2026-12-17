/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Energy

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate

/-- This also covers *approximate* clearance. The outgoing centered equation
bounds the bonds below if Ψ has little rebound. No assumption on the other sites. -/
theorem rebound_tradeoff (x y : Slice) (i : Site) (hx : ‖x.p i‖ = 1)
    (hy : y.p i = 0) (hc : ‖y.c i‖ ≤ 19) (u : ℝ) (hu : 0 ≤ u) :
    6859*u*(1-‖(step h x y).p i‖) ≤ 722*links y i + 24*u^2 := by
  have a := congrArg norm (at_node x y i hy)
  rw [norm_mul,norm_mul,norm_star] at a
  change _ = ‖(2/130321:ℂ)‖ * ‖y.c i‖ * ‖net y i‖ at a
  norm_num at a
  have b := mul_le_mul_of_nonneg_right hc (norm_nonneg (net y i))
  have e := norm_sub_le ((step h x y).p i + x.p i) ((step h x y).p i)
  rw [add_sub_cancel_left,hx] at e
  have low : 6859*(1-‖(step h x y).p i‖) ≤ 2*‖net y i‖ := by linarith
  have hs : 2*u * ‖net y i‖ ≤ 722 * links y i + 24 * u^2 := by
    unfold links net
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : (0:ℝ) ≤ 2*u)).trans ?_
    rw [← total_weight, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    have hw := weight_pos d
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,wt,Complex.normSq_eq_norm_sq]
    linarith only [mul_nonneg hw.le (sq_nonneg (‖area y (nb i d)‖ - u))]
  linarith only [hs,mul_le_mul_of_nonneg_left low hu]

theorem cost_of_clearance (x y : Slice) (i : Site) (hx : ‖x.p i‖ = 1)
    (hy : y.p i = 0) (hz : (step h x y).p i = 0) (hc : ‖y.c i‖ ≤ 19) :
    678 < links y i := by
  have b := rebound_tradeoff x y i hx hy hc 143 (by norm_num)
  rw [hz,norm_zero] at b
  linarith

theorem clearance_increases_energy (x : Slice) (hx : Pulse x)
    (clear : load (packet x 2) (packet x 3) O = 0) :
    energy (packet x 1) (packet x 2) O < 375 ∧
    678 < links (packet x 2) O ∧
    678 < energy (packet x 2) (packet x 3) O := by
  have node := (common x hx).empty
  rw [load,node] at clear
  simp [wt,h] at clear
  simp only [packet,run] at node clear ⊢
  have cost := cost_of_clearance now (step h x now) O (by simp [now]) node clear (chi_bound x hx O)
  exact ⟨before_energy x hx,cost,cost.trans_le (energy_ge _ _ _ node)⟩

theorem no_quiet_exit (x : Slice) (hx : Pulse x) :
    1/4 < ‖(packet x 3).p O‖ ∨
    energy (packet x 1) (packet x 2) O < links (packet x 2) O := by
  have node := (common x hx).empty
  simp only [packet,run] at node ⊢
  by_cases ha : 1/4 < ‖(step h now (step h x now)).p O‖
  · exact Or.inl ha
  right
  have e := rebound_tradeoff now (step h x now) O (by simp [now]) node (chi_bound x hx O)
    107 (by norm_num)
  linarith [before_energy x hx]

end Dent
