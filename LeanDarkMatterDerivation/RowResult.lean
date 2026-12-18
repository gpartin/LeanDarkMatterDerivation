/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowScale

noncomputable section
namespace Dent.Rows
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (Pattern standing travel EqualAt clip tick_eq record inward bond_same)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

abbrev moving := twist travel
abbrev still := twist standing
theorem km : moving.k = ((0:ℤ):ℂ) := by simp [moving,twist]
theorem kf : evenMode.k = ((2:ℤ):ℂ) := by simp [evenMode]

attribute [local irreducible] run trial meter base factor depth signed track

theorem delay (d) (hd : 7 ≤ d) :
    clock (run d moving true 2) sensor ^ 2 = clock (run d moving false 2) sensor ^ 2 ∧
    clock (run d moving true 3) sensor ^ 2 < clock (run d evenMode true 3) sensor ^ 2 ∧
    clock (run d evenMode true 3) sensor ^ 2 < clock (run d moving false 3) sensor ^ 2 := by
  obtain ⟨_,a,b,c,_⟩ := signal
  have z (n) : 0 < (base n:ℝ)^2 := by have := positive n;positivity
  have p : (depth true 0 1:ℝ) = (depth false 0 1:ℝ) := by exact_mod_cast a
  have q : (depth true 0 2:ℝ) < (depth true 2 2:ℝ) := by exact_mod_cast b
  have t : (depth true 2 2:ℝ) < (depth false 0 2:ℝ) := by exact_mod_cast c
  rw [depth_ok km d true 1 (by omega),depth_ok km d false 1 (by omega)] at p
  rw [depth_ok km d true 2 (by omega),depth_ok kf d true 2 (by omega)] at q
  rw [depth_ok kf d true 2 (by omega),depth_ok km d false 2 (by omega)] at t
  exact ⟨mul_left_cancel₀ (by norm_num : (361:ℝ) ≠ 0) (mul_left_cancel₀ (z 1).ne' p),
    (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 361)).mp ((mul_lt_mul_iff_right₀ (z 2)).mp q),
    (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 361)).mp ((mul_lt_mul_iff_right₀ (z 2)).mp t)⟩

theorem unpack (n : ℕ) (l : 2 ≤ n) (u : n ≤ 4) :
    0 < signed true 2 n ∧ signed false 0 n = 0 ∧ margin n := by
  interval_cases n
  · exact ⟨step_three.1,step_three.2.2,margins.1⟩
  · exact ⟨step_four.1,step_four.2.2,margins.2.1⟩
  · exact ⟨step_five.1,step_five.2.2,margins.2.2⟩

theorem bracket (d n) (hd : 7 ≤ d) (l : 3 ≤ n) (u : n ≤ 5) :
    meter d moving false n = 0 ∧ 0 < meter d evenMode true n ∧
    101 * meter d evenMode true n < 100 * meter d moving true n ∧
    100 * meter d moving true n < 103 * meter d evenMode true n ∧
    meter d moving true n = meter d still true n := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a,b,c⟩ := unpack n (by omega) (by omega)
    have r : 0 < (signed true 2 n:ℝ) := by exact_mod_cast a
    have q : 101*(signed true 2 n:ℝ) < 100*(signed true 0 n:ℝ) ∧
        100*(signed true 0 n:ℝ) < 103*(signed true 2 n:ℝ) := by
      unfold margin at c;exact_mod_cast c
    have f := pos n
    have m := scaled km d true n (by omega)
    have s := scaled kf d true n (by omega)
    have w := scaled km d false n (by omega)
    rw [b,Int.cast_zero,mul_zero] at w
    refine ⟨(mul_eq_zero.mp w).resolve_left f.ne',?_,?_,?_,matched_meter d _ (by omega)⟩
    · exact (mul_pos_iff_of_pos_left f).mp (s.symm ▸ mul_pos (by norm_num : (0:ℝ) < 8) r)
    · apply (mul_lt_mul_iff_right₀ f).mp
      linarith only [m,s,q.1]
    · apply (mul_lt_mul_iff_right₀ f).mp
      linarith only [m,s,q.2]

end Dent.Rows
