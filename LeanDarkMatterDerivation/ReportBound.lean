/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CostData

noncomputable section
namespace Dent.WakeTest.Budget
open Dent.Ring.Return
open Dent.Sheets hiding field
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G

open Dent.WakeTest.Memory
open Ring.Plane (share share_id)
open Inference.Region (ball enclosed gather)
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2


open V37WeakSourceBalance

def raw (g : Site → ℝ) := ∑ i ∈ ball, ∑ j, c19Weight j * (g i - g (nb i j))

theorem upper {a b : Field} {m : ℤ} {g k : Site → G}
    (p : 0 < m) (ha : enc m g a) (hb : enc m k b) :
    (m:ℝ) * raw (fun i => ‖a i‖ - ‖b i‖) ≤ (ceilingN g k : ℝ) := by
  have mp : (0:ℝ) < m := by exact_mod_cast p
  have h (i : Site) :
      (m:ℝ) * (‖a i‖ - ‖b i‖) ≤ (high (g i) (k i) : ℝ) ∧
      (low (g i) (k i) : ℝ) ≤ (m:ℝ) * (‖a i‖ - ‖b i‖) := by
    have v := bounds (g i)
    have w := bounds (k i)
    rw [ha i,norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp] at v
    rw [hb i,norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp] at w
    simp only [high,low,mul_sub];push_cast
    exact ⟨sub_le_sub v.2 w.1,sub_le_sub v.1 w.2⟩
  rw [raw,ceilingN,region_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [weighted_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm,mul_sub (m:ℝ),Int.cast_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h i).1 (h _).2) (weight_pos j).le

theorem report_raw (n) : report n = (2*D/χref)*raw (Memory.gap n) := by
  simp only [report,enclosed,Inference.decode,FlatClock.L,radialLaplacian,normalizedWeight,
    signal_eq,raw,Finset.mul_sum,nb]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _;ring

attribute [local irreducible] field report ceilingN
theorem magnitude {n : ℕ} {m : ℤ} {X : Bool → Frame} (p : 0 < m)
    (a : ∀ s, Represents m (X s) (field s n)) :
    (floorN X:ℝ) ≤ (m:ℝ)*raw (Memory.gap n) ∧ (m:ℝ)*raw (Memory.gap n) ≤ (cap X:ℝ) := by
  have k := upper p (a false).c (a true).c
  have u := upper p (a true).c (a false).c
  have r : raw (fun i => ‖(field true n).c i‖ - ‖(field false n).c i‖) =
      -raw (Memory.gap n) := by
    simp only [raw,← Finset.sum_neg_distrib,← mul_neg,neg_sub]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    unfold Memory.gap;ring
  rw [r,mul_neg] at u
  unfold floorN cap
  rw [Int.cast_neg]
  exact ⟨neg_le.mp u,by unfold Memory.gap; exact k⟩

theorem calibrated_factor : 42 < 2*D/χref ∧ 2*D/χref < 43 := by
  norm_num [D,bath,Stage2.slope,Stage2.w]

theorem report_interval {n : ℕ} {m l u : ℤ} {X : Bool → Frame} (p : 0 < m)
    (a : ∀ s, Represents m (X s) (field s n)) (hl : 0 < l)
    (t : l*m < 1000*floorN X ∧ 1000*cap X < u*m) :
    42*((l:ℝ)/1000) < report n ∧ report n < 43*((u:ℝ)/1000) := by
  have mp : (0:ℝ) < m := by exact_mod_cast p
  have lp : (0:ℝ) < l := by exact_mod_cast hl
  have h₁ : (l:ℝ)*m < 1000*(floorN X:ℝ) := by exact_mod_cast t.1
  have h₂ : 1000*(cap X:ℝ) < (u:ℝ)*m := by exact_mod_cast t.2
  obtain ⟨v,w⟩ := magnitude p a
  have low : (l:ℝ)/1000 < raw (Memory.gap n) := by
    apply (mul_lt_mul_iff_right₀ mp).mp;linarith only [v,h₁]
  have high : raw (Memory.gap n) < (u:ℝ)/1000 := by
    apply (mul_lt_mul_iff_right₀ mp).mp;linarith only [w,h₂]
  have pos := lt_trans (by positivity : (0:ℝ) < l/1000) low
  rw [report_raw]
  exact ⟨(mul_lt_mul_of_pos_left low (by norm_num : (0:ℝ) < 42)).trans
      (mul_lt_mul_of_pos_right calibrated_factor.1 pos),
    (mul_lt_mul_of_pos_right calibrated_factor.2 pos).trans
      (mul_lt_mul_of_pos_left high (by norm_num))⟩

end Dent.WakeTest.Budget
