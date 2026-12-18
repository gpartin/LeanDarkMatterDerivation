/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadSpatial

noncomputable section
namespace Dent.Reload
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (EqualAt clip tick_eq inward)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.Ring.Return G

def bandN (n : ℕ) (l u : ℤ) :=
  l^2*(base (n+1))^2 ≤ 1000000*(code n 0 false).mag ∧
  1000000*(code n 0 false).mag ≤ u^2*(base (n+1))^2
instance (n l u) : Decidable (bandN n l u) := by unfold bandN;infer_instance
set_option maxRecDepth 32000 in
set_option maxHeartbeats 18000000 in
theorem levels : bandN 0 18940 18941 ∧ bandN 1 18880 18895 ∧
    bandN 2 18750 18860 ∧ bandN 3 18500 18750 := by decide +kernel

attribute [local irreducible] point base lineAt
theorem bandReal {n l u} (b : bandN n l u) (p : 0 ≤ u) :
    (l:ℝ) ≤ 1000*magnitude true n 0 false ∧ 1000*magnitude true n 0 false ≤ (u:ℝ) := by
  have a : (l:ℝ)^2*(base (n+1):ℝ)^2 ≤ 1000000*((code n 0 false).mag:ℝ) ∧
      1000000*((code n 0 false).mag:ℝ) ≤ (u:ℝ)^2*(base (n+1):ℝ)^2 := by
    unfold bandN at b;exact_mod_cast b
  have z : (code n 0 false).val = (base (n+1):ℂ)*coord true n 0 false :=
    (point_ok true n).a 0
  have e : ((code n 0 false).mag:ℝ) = (base (n+1):ℝ)^2 * magnitude true n 0 false ^2 := by
    rw [WakeTest.Budget.norm_enc z,magnitude,wt,Real.sq_sqrt (Complex.normSq_nonneg _)]
  rw [e] at a
  have t : 0 < (base (n+1):ℝ)^2 := by have := positive (n+1);positivity
  have c : (l:ℝ)^2 ≤ 1000000*magnitude true n 0 false ^2 ∧
      1000000*magnitude true n 0 false ^2 ≤ (u:ℝ)^2 := by
    constructor <;> apply (mul_le_mul_iff_left₀ t).mp <;> linarith only [a]
  have g : 0 ≤ magnitude true n 0 false := Real.sqrt_nonneg _
  have r : 0 ≤ (u:ℝ) := by exact_mod_cast p
  constructor <;> nlinarith

def dent (n : ℕ) := 19 - magnitude true n 0 false

theorem deepens :
    59/1000 ≤ dent 0 ∧ dent 0 ≤ 60/1000 ∧
    45/1000 ≤ dent 1 - dent 0 ∧ dent 1 - dent 0 ≤ 61/1000 ∧
    dent 1 < dent 2 ∧ dent 2 ≤ dent 3 := by
  have a := bandReal levels.1 (by decide)
  have b := bandReal levels.2.1 (by decide)
  have c := bandReal levels.2.2.1 (by decide)
  have f := bandReal levels.2.2.2 (by decide)
  norm_num at a b c f
  unfold dent
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

end Dent.Reload
