/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadEnergy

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

/-- Full static clock conversion including the probe, per transverse cell. -/
def full (s : Bool) (n : ℕ) :=
  let m := fun x => magnitude s n x false + magnitude s n x true
  38*6*(m 1 - m 0 + (m (-2) - m (-1)))

theorem split (n) : projection n = full true n - full false n := by
  unfold projection full side gapSum gap
  dsimp only;ring

def code (n : ℕ) (x : ℤ) (o : Bool) :=
  if o then (point true n).b x else (point true n).a x

def localBound (x y : ℤ) :=
  1870^2*(base 3)^2 ≤ 10000*(code 2 x false).mag ∧
  1895^2*(base 3)^2 ≤ 10000*(code 2 x true).mag ∧
  10000*(code 2 y false).mag ≤ 1901^2*(base 3)^2 ∧
  10000*(code 2 y true).mag ≤ 1901^2*(base 3)^2

instance (x y) : Decidable (localBound x y) := by unfold localBound;infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 14000000 in
theorem check : localBound 0 1 ∧ localBound (-1) (-2) := by decide +kernel

attribute [local irreducible] point base lineAt
theorem scale (x o) :
    ((code 2 x o).mag:ℝ) = (base 3:ℝ)^2 * magnitude true 2 x o ^2 := by
  have v : (code 2 x o).val = (base 3:ℂ)*coord true 2 x o := by
    cases o
    · exact (point_ok true 2).a x
    · exact (point_ok true 2).b x
  rw [WakeTest.Budget.norm_enc v,magnitude,wt,Real.sq_sqrt (Complex.normSq_nonneg _)]

theorem cap {x y} (v : localBound x y) :
    magnitude true 2 y false + magnitude true 2 y true -
      (magnitude true 2 x false + magnitude true 2 x true) ≤ 37/100 := by
  have p : 0 < (base 3:ℝ)^2 := by have := positive 3;positivity
  have lo (o) (k : ℤ) (a : k^2*(base 3)^2 ≤ 10000*(code 2 x o).mag) :
      (k:ℝ) ≤ 100*magnitude true 2 x o := by
    have h : (k:ℝ)^2*(base 3:ℝ)^2 ≤ 10000*((code 2 x o).mag:ℝ) := by exact_mod_cast a
    rw [scale] at h
    have g : (k:ℝ)^2 ≤ 10000*magnitude true 2 x o ^2 := by
      apply (mul_le_mul_iff_left₀ p).mp;linarith only [h]
    have z : 0 ≤ magnitude true 2 x o := Real.sqrt_nonneg _
    nlinarith
  have hi (o) (a : 10000*(code 2 y o).mag ≤ 1901^2*(base 3)^2) :
      100*magnitude true 2 y o ≤ 1901 := by
    have h : 10000*((code 2 y o).mag:ℝ) ≤ 1901^2*(base 3:ℝ)^2 := by exact_mod_cast a
    rw [scale] at h
    have g : 10000*magnitude true 2 y o ^2 ≤ 1901^2 := by
      apply (mul_le_mul_iff_left₀ p).mp;linarith only [h]
    nlinarith
  have a := lo false 1870 v.1
  have b := lo true 1895 v.2.1
  norm_num at a b
  linarith [hi false v.2.2.1,hi true v.2.2.2]

attribute [local irreducible] bill magnitude
theorem undercount (d) (hd : 7 ≤ d) :
    full true 2 < 169 ∧ 220 ≤ cost d true 2 ∧ full true 2 < cost d true 2 := by
  have a : full true 2 < 169 := by
    simp only [full]
    linarith only [cap check.1,cap check.2]
  have b : 220 ≤ cost d true 2 := by
    unfold cost
    linarith only [expense d (by omega) (x := 0) (Or.inl rfl),
      expense d (by omega) (x := -1) (Or.inr rfl),paid d true 2 0 1,paid d true 2 (-1) 1]
  exact ⟨a,b,by linarith⟩

end Dent.Reload
