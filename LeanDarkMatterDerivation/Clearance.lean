/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Witness
import Mathlib.Tactic.Linarith

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate

theorem weighted_bound (f : Field) (i : Site) (m : ℝ)
    (hf : ∀ d, ‖f (nb i d)‖ ≤ m) :
    ‖∑ d, (c19Weight d : ℂ) * f (nb i d)‖ ≤ 24*m := by
  refine (norm_sum_le _ _).trans ?_
  rw [← total_weight, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d _
  have hpos : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
  rw [norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left (hf d) hpos

theorem at_node (x y : Slice) (i : Site) (hy : y.p i = 0) :
    (step h x y).p i + x.p i =
      2/130321 * star (y.c i) * (∑ d, (c19Weight d : ℂ) * area y (nb i d)) := by
  simp only [step,ap,mean_lap,hy,area,h]
  push_cast
  ring

/-- Sharp one-step obstruction. With no local Ψ at the intermediate layer,
only the neighboring area field can prevent a rebound. -/
theorem node_bound (x y : Slice) (i : Site) (hy : y.p i = 0)
    (hc : ‖y.c i‖ ≤ 19) (hc' : ∀ d, ‖y.c (nb i d)‖ ≤ 19) (M : ℝ)
    (hp : ∀ d, ‖y.p (nb i d)‖ ≤ M) :
    ‖(step h x y).p i + x.p i‖ ≤ (48/361)*M := by
  have hw := weighted_bound (area y) i (19*M) (by
    intro d
    rw [area,norm_mul]
    exact mul_le_mul (hc' d) (hp d) (norm_nonneg _) (by norm_num))
  rw [at_node x y i hy,norm_mul,norm_mul,norm_star]
  norm_num
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hw (norm_nonneg _)
    (by norm_num)).trans ?_
  exact le_of_eq (by ring)

theorem chi_bound (x : Slice) (hx : Pulse x) (i : Site) :
    ‖(step h x now).c i‖ ≤ 19 := by
  have hd : ‖dent‖ ≤ 19 := by
    have e := dent_strict.2
    unfold wt at e
    rw [Complex.normSq_eq_norm_sq] at e
    nlinarith
  have e : (step h x now).c i = (released 0).c i := by
    simp only [released,step,hx.initial,launch]
  rw [e]
  by_cases ho : i = O
  · subst i; rwa [dent_O]
  by_cases hr : i = R
  · subst i; rwa [dent_R,norm_star]
  rw [release_c]
  norm_num [wave,ho,hr,wt]

/-- Absolute clearance in this pulse family demands a large displaced field. -/
theorem large_neighbor (x : Slice) (hx : Pulse x)
    (hempty : (step h now (step h x now)).p O = 0) :
    ∃ d : C19Neighbor, 7 < ‖(step h x now).p (nb O d)‖ := by
  by_contra! hsmall
  have node : (step h x now).p O = 0 := by
    simpa only [packet,run] using (common x hx).empty
  have hle := node_bound now (step h x now) O node (chi_bound _ hx _)
    (fun _ => chi_bound _ hx _) 7 hsmall
  rw [hempty] at hle
  norm_num [now] at hle

theorem bare_near (d : C19Neighbor) : ‖(step h bare now).p (nb O d)‖ ≤ 48/361 := by
  by_cases hd : d = 0
  · subst d
    have hrec : (step h bare now).p R = 4/361 := by
      simpa only [packet,run] using two_site_passage.received
    change ‖(step h bare now).p R‖ ≤ _
    rw [hrec]
    norm_num
  have hr := mt (faceR d).mp hd
  obtain ⟨hb,hn⟩ := no_aux (nb O d) (face0 d) hr
  change wave (nb O d) = 0 at hn
  have normW : ∀ i, ‖wave i‖ ≤ 1 := by
    intro i
    unfold wave
    split
    · simp
    · split <;> simp
  have bound := weighted_bound wave (nb O d) 1 (fun _ => normW _)
  have hl : ‖lap wave (nb O d)‖ ≤ 24 := by
    rw [mean_lap,hn]
    simpa using bound
  have e : (step h bare now).p (nb O d) = -(2/361)*lap wave (nb O d) := by
    simp only [step,hb,ap,lap_area]
    simp [now,hn,h]
    ring
  rw [e,norm_mul]
  norm_num
  linarith

theorem bare_rebound : 49/50 < ‖(packet bare 3).p O‖ := by
  have node : (step h bare now).p O = 0 := by
    simpa only [packet,run] using two_site_passage.empty
  have bn := node_bound now (step h bare now) O node (chi_bound _ barePulse _)
    (fun _ => chi_bound _ barePulse _) _ bare_near
  have e : ‖(packet bare 3).p O + 1‖ ≤ (48/361)*(48/361) := by
    simpa only [packet,run,now,wave_O] using bn
  have ne := norm_sub_le ((packet bare 3).p O + 1) ((packet bare 3).p O)
  rw [add_sub_cancel_left,norm_one] at ne
  linarith

end Dent
