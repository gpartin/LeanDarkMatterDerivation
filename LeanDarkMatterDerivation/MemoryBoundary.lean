/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.MemoryLocal

import LeanDarkMatterDerivation.ExteriorCheck

noncomputable section
namespace Dent.WakeTest.Memory
open Dent.Ring.Return Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G


open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2
open Dent.Inference.Region (enclosed ball emitted member gather boundary outward)

def signal (n : ℕ) (i : Site) := observedSheet (field true n) i - observedSheet (field false n) i
def report (n : ℕ) := enclosed ball (signal n)

theorem signal_eq (n i) : signal n i = gap n i / χref := by
  have a (v : Duo) : clock v i = ‖v.c i‖ / 19 := by
    change Real.sqrt (density (cz (v.c i))) / 19 = _
    rw [den_c,wt,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  rw [signal,observedSheet,observedSheet,a,a,gap];ring

theorem off (i) (o : i ≠ O) (r : i ≠ R) : signal 2 i = 0 := by
  rw [signal_eq,gap,second,second]
  simp [Y,sample,medium,profile,o,r]

theorem onset : report 2 = 2*D*(10 * (gap 2 R / χref)) := by
  have k (i) (g : i ∉ ball) : signal 2 i = 0 :=
    off i (fun a => g (a.symm ▸ Inference.Region.here)) (fun a => g (a.symm ▸ member 0))
  rw [report,emitted _ k,Finset.sum_eq_single 0]
  · rw [signal_eq];rfl
  · intro j _ hj; rw [off _ (face0 j) (mt (faceR j).mp hj),mul_zero]
  · simp

attribute [local irreducible] field gap signal C3n e

def credit (j : C19Neighbor) : ℝ := if j = 0 then 1040/10000 else -11/10000

/-- Uniform bounds include every exterior neighbor and allow adverse differences. -/
theorem margin (j k) (hk : nb (nb O j) k ∉ ball) :
    credit j / χref ≤ signal 3 (nb O j) - signal 3 (nb (nb O j) k) := by
  have u := (depth3 _ ((outside j k).resolve_left hk)).2
  rw [signal_eq,signal_eq,← sub_div]
  apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < χref)).mpr
  norm_num at u
  by_cases g : j = 0
  · subst j
    change 1040/10000 ≤ gap 3 R - _
    have a := (depth3 _ early.2.2.2).1
    norm_num at a
    linarith
  · simp only [credit,g,ite_false]
    have a := (depth3 _ (inner j g)).1
    norm_num at a
    linarith

theorem shell_bound (j : C19Neighbor) :
    (if j.val < 6 then 10 else 15 : ℝ)*(credit j / χref) ≤
      Inference.Region.crossing ball (signal 3) (nb O j) := by
  rw [← outward,Finset.sum_mul,Inference.Region.crossing]
  apply Finset.sum_le_sum
  intro k _
  by_cases g : nb (nb O j) k ∈ ball
  · simp [g]
  · simp only [g,ite_false]
    exact mul_le_mul_of_nonneg_left (margin j k g) (by unfold c19Weight;split <;> norm_num)

theorem regional : 0 < report 2 ∧ report 2 < report 3 := by
  have pos := mul_pos (by norm_num : (0:ℝ) < 2) background_interior.2.1
  have b := depth2 R early.2.1
  rw [onset,report,boundary,gather]
  have z : Inference.Region.crossing ball (signal 3) O = 0 := by simp [Inference.Region.crossing,member]
  rw [z,zero_add]
  refine ⟨mul_pos pos (mul_pos (by norm_num) (div_pos (by linarith) (by norm_num))),
    mul_lt_mul_of_pos_left (lt_of_lt_of_le ?_ (Finset.sum_le_sum fun j _ => shell_bound j)) pos⟩
  norm_num [credit,Fin.sum_univ_succ]
  linarith

end Dent.WakeTest.Memory
