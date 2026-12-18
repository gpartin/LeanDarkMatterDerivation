/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.WakeMotion
import LeanDarkMatterDerivation.WakeScale

noncomputable section
namespace Dent.WakeTest
open Dent.Ring.Return
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


theorem pos {r : ℤ} (p : 0 < r) : 0 < (factorD r:ℝ) := by
  unfold factorD;positivity

theorem unpack {r n a b : ℤ} {q : ℝ} (hr : 0 < r)
    (s : (factorD r:ℝ)*q = (n:ℝ)) (t : between r n a b) :
    (a:ℝ)/10^9 < q ∧ q < (b:ℝ)/10^9 := by
  have l : (a:ℝ)*factorD r < (n:ℝ)*10^9 := by exact_mod_cast t.1
  have u : (n:ℝ)*10^9 < (b:ℝ)*factorD r := by exact_mod_cast t.2
  rw [← s] at l u
  constructor <;> apply (mul_lt_mul_iff_right₀ (pos hr)).mp <;> linarith

theorem dp : 0 < d := by decide
theorem ep : 0 < e := by unfold e d denominator; positivity

attribute [local irreducible] cutFlow sample next reading factorD d e prior runProbe

theorem control (l : Bool) :
    cutFlow (sample false l false) = 0 ∧ cutFlow (next false l false) = 0 ∧
    reading false l false = 1 := by
  have a := early_scale false l false
  have b := late_scale false l false
  rw [(blank l).1,Int.cast_zero] at a
  rw [(blank l).2,Int.cast_zero] at b
  have x := (mul_eq_zero.mp a).resolve_left (pos dp).ne'
  have y := (mul_eq_zero.mp b).resolve_left (pos ep).ne'
  exact ⟨x,y,by linarith only [x,y,ledger false l false]⟩

theorem generated :
    80937/10^9 < reading true false false - reading false false false ∧
    reading true false false - reading false false false < 80939/10^9 := by
  have a := unpack dp (early_scale _ _ _) residual.1
  have b := unpack ep (late_scale _ _ _) residual.2
  norm_num at a b
  rw [(control false).2.2]
  constructor <;> linarith only [a,b,ledger true false false]

theorem at_release :
    79785/10^9 < reading true true false - reading false true false ∧
    reading true true false - reading false true false < 79787/10^9 := by
  have a := unpack dp (early_scale _ _ _) matched.1
  have b := unpack ep (late_scale _ _ _) matched.2
  norm_num at a b
  rw [(control true).2.2]
  constructor <;> linarith only [a,b,ledger true true false]

theorem same_start :
    cutFlow (sample true true true) < 0 ∧ 0 < cutFlow (next true true true) ∧
    25259/10^9 < reading true true true - reading false true false ∧
    reading true true true - reading false true false < 25261/10^9 := by
  have a := unpack dp (early_scale _ _ _) identical.1
  have b := unpack ep (late_scale _ _ _) identical.2
  norm_num at a b
  rw [(control true).2.2]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,ledger true true true]

theorem phase_test (l k : Bool) (p : k = true → l = true) :
    0 < totalDrive (next true l k) := by
  apply (condition _ (small_next _ _ _)).mp
  cases k
  · cases l
    · exact lt_trans (by norm_num) (unpack ep (late_scale _ _ _) residual.2).1
    · exact lt_trans (by norm_num) (unpack ep (late_scale _ _ _) matched.2).1
  · rw [p rfl]
    exact same_start.2.1

end Dent.WakeTest
