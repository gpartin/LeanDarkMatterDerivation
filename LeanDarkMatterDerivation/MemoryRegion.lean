/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.MemoryCut

import LeanDarkMatterDerivation.MemoryLedger

noncomputable section
namespace Dent.WakeTest.Memory
open Dent.Ring.Return Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G


open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2
open Inference.Region (ball enclosed)
attribute [local irreducible] field P3 U3 C3n e d diff chiNum

theorem exact_full (s i) : (lastC s true i).val = f*(field s 4).c i := by
  have a : (diff (AU s) i).val = (e:ℂ)^2*lap (area (probe (Z s))) i := by
    rw [← Int.cast_pow];exact diff_enc (area_enc (c3 s) (u3 s)) i
  have b : (diff (AP s) i).val = (e:ℂ)^2*lap (area (row (Z s))) i := by
    rw [← Int.cast_pow];exact diff_enc (area_enc (c3 s) (p3 s)) i
  rw [fourth,masks]
  simp only [ite_true]
  exact chi_ok e _ _ _ _ _ _ _ (Y s) (Z s) i (lift2 _ _ (c2 s i))
    (p3 s _) (u3 s _) (c3 s _) a b (diff_enc (c3 s) _)

theorem exact_past (i) : (rem i).val = f*past i := by
  have v : past i = (tick (Y true) (silent (Z true))).c i := by
    rw [components,second,third]
    simp only [tick,reaction,silent,ac,row,probe,star_zero,zero_mul,mul_zero,
      show wt 0 = 0 by simp [wt]];push_cast;ring
  have a : (diff (AU true) i).val = (e:ℂ)^2*lap (area (probe (Z true))) i := by
    rw [← Int.cast_pow];exact diff_enc (area_enc (c3 true) (u3 true)) i
  rw [v,rem,masks]
  simp only [Bool.false_eq_true,ite_false]
  exact nodeC e _ _ _ _ _ (Y true) (silent (Z true)) i (lift2 _ _ (c2 true i))
    rfl (u3 true _) (c3 true _) a (diff_enc (c3 true) _)

theorem inner_bounds (i) {a b : ℤ} (v : prices i a b) :
    (a:ℝ)/10000/χref < memory i ∧ (b:ℝ)/10000/χref < refill i :=
  ⟨div_lt_div_of_pos_right (low_bound f_pos (exact_full false i) (exact_past i) v.1) (by norm_num),
   div_lt_div_of_pos_right (low_bound f_pos (exact_past i) (exact_full true i) v.2) (by norm_num)⟩

theorem outer_bounds (j k) (z : nb (nb O j) k ∉ ball) :
    memory (nb (nb O j) k) < 36/10000/χref ∧ refill (nb (nb O j) k) < 3/10000/χref := by
  have t := (outer_last j k).resolve_left z
  have a := upper_bound f_pos (exact_full false (nb (nb O j) k)) (exact_past _) t.1
  have b := upper_bound f_pos (exact_past (nb (nb O j) k)) (exact_full true _) t.2
  push_cast at a b
  exact ⟨div_lt_div_of_pos_right a (by norm_num),div_lt_div_of_pos_right b (by norm_num)⟩

theorem separate :
    0 < enclosed ball memory ∧ 0 < enclosed ball refill ∧
    report 4 = enclosed ball memory + enclosed ball refill := by
  have a := inner_bounds _ renewed_at_face
  have b (j) (h : j ≠ 0) := inner_bounds _ (inner_last j h)
  push_cast at a
  refine ⟨positive_cut _ _ (-4/10000) _ a.1 ?_ (fun j k h => (outer_bounds j k h).1) (by norm_num),
    positive_cut _ _ (-4/10000) _ a.2 ?_ (fun j k h => (outer_bounds j k h).2) (by norm_num),
    add_up⟩
  · intro j hj;have w := (b j hj).1;push_cast at w;exact w
  · intro j hj;have w := (b j hj).2;push_cast at w;exact w

end Dent.WakeTest.Memory
