/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.FlatReference

noncomputable section
namespace Dent.WakeTest.Scale
open Dent.Ring.Return
open Dent.Sheets hiding field
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G
open Dent.WakeTest.Memory Dent.WakeTest.Budget
open Inference.Region (ball)
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

/-- In the static, real, weak balance, twice the weighted spatial
difference of the dent balances 19 times the density. The energy
coefficient is fixed independently by the rest reference. -/
theorem static_factor {density curvature : ℝ} (b : 2*curvature = 19*density) :
    38*curvature = 361*density := by linarith

/-- Linear coefficient of the native radial spring plus well, with
arbitrary real dent v. The flat well first contributes at order five. -/
def restoring (v : Site → ℝ) (t : ℝ) (i : Site) :=
  let c : Field := fun j => ↑(19-t*v j : ℝ)
  (ac ⟨fun _ => 0,c⟩ i).re

theorem spring (v : Site → ℝ) (i : Site) :
    HasDerivAt (fun t => restoring v t i)
      (2 * ∑ j, c19Weight j*(v i - v (nb i j))) 0 := by
  let L := ∑ j, c19Weight j*(v i - v (nb i j))
  have r : (fun t => restoring v t i) =
      fun t : ℝ => -(3*((19-t*v i)^2-361)^5/19^8)*(19-t*v i) + 2*t*L := by
    funext t
    have b : lap (fun j => ↑(19-t*v j : ℝ)) i = ↑(-t*L) := by
      unfold lap scalarC19Laplacian L
      rw [Finset.mul_sum,Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold nb; push_cast;ring
    simp only [restoring,ac,b]
    simp only [Complex.zero_re,Complex.zero_im,star_zero,mul_zero,zero_mul,sub_zero,
      Complex.sub_re,neg_mul,Complex.neg_re,Complex.ofReal_re,
      Complex.mul_re,Complex.ofReal_im,wt,Complex.normSq_apply]
    simp only [Complex.re_ofNat]
    ring
  rw [r]
  have d := hasDerivAt_id' (0:ℝ)
  have e := (d.mul_const (v i)).const_sub 19
  have g := (((((e.pow 2).sub_const 361).pow 5).const_mul 3).div_const (19^8)).neg.mul e
  convert g.add ((d.const_mul 2).mul_const L) using 1
  norm_num [L]

def slope (n : ℕ) := raw (Memory.gap n)
def spatial (n : ℕ) := 38 * slope n

theorem from_records (n : ℕ) (l : 2 ≤ n) (u : n ≤ 4) :
    spatial n = 38*raw (fun i => 19*(localRead false n i - localRead true n i)) := by
  unfold spatial slope
  congr 2
  funext i
  rw [read_eq false n i l u,read_eq true n i l u]
  change ‖(field false n).c i‖ - ‖(field true n).c i‖ =
    19 * (Real.sqrt (density (cz ((field false n).c i))) / 19 -
      Real.sqrt (density (cz ((field true n).c i))) / 19)
  rw [den_c,den_c,wt,wt,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  ring

attribute [local irreducible] observer expense field report raw

theorem comparison (n : ℕ) (l : 2 ≤ n) (u : n ≤ 4) :
    0 < slope n ∧ 0 < spatial n ∧ spatial n < observer n ∧ 6*spatial n < expense n := by
  obtain ⟨_,m,a,b,_⟩ := stage_four n l u
  have q : observer n = (2*D/χref)*slope n := m.trans (report_raw n)
  have p : 0 < slope n := by
    by_contra! h
    have k := mul_nonpos_of_nonneg_of_nonpos
      (le_trans (by norm_num : (0:ℝ) ≤ 42) calibrated_factor.1.le) h
    exact (not_lt.mpr k) (q ▸ a)
  have j : spatial n < observer n := by
    rw [q,spatial]
    exact mul_lt_mul_of_pos_right ((by norm_num : (38:ℝ) < 42).trans calibrated_factor.1) p
  exact ⟨p,mul_pos (by norm_num) p,j,by linarith only [j,b]⟩

/-- Even a free scalar cannot calibrate both readings simultaneously. -/
theorem no_scalar : ¬ ∃ k : ℝ, ∀ n, 2 ≤ n → n ≤ 4 → k*slope n = expense n := by
  rintro ⟨k,hk⟩
  have p := (comparison 2 (by decide) (by decide)).1
  have q := (comparison 3 (by decide) (by decide)).1
  have v (n : ℕ) (l : 2 ≤ n) (u : n ≤ 4) :
      observer n = 2*D/χref*slope n := (report_eq n l u).trans (report_raw n)
  have a := reading2
  have b := reading3
  have t := mul_lt_mul_of_pos_right calibrated_factor.1 p
  have z := mul_lt_mul_of_pos_right calibrated_factor.2 q
  rw [← v 2 (by decide) (by decide)] at t
  rw [← v 3 (by decide) (by decide)] at z
  rcases le_total k 500 with e|e
  · linarith only [mul_le_mul_of_nonneg_right e p.le,hk 2 (by decide) (by decide),a.2.1,a.2.2.1,t]
  · linarith only [mul_le_mul_of_nonneg_right e q.le,hk 3 (by decide) (by decide),b.1,b.2.2.2,z]

end Dent.WakeTest.Scale
