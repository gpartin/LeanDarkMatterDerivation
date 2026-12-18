/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadBounds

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

def site (x y : ℤ) : Site := ![x,y,0]
def bill (d s n x y) :=
  nativeEnergy (fields (scene d s n)) (fields (scene d s (n+1))) (site x y)
def cost (d s n) :=
  bill d s n 0 0 + bill d s n (-1) 0 + bill d s n 0 1 + bill d s n (-1) 1

theorem lowerEnergy (x y : Duo) i :
    361/2*wt (y.p i-x.p i) + wt (x.c i)*wt (x.p i)/2 ≤
    nativeEnergy (fields x) (fields y) i := by
  rw [WakeTest.Budget.transverse]
  have z : ∀ a : ℂ, 0 ≤ wt a := Complex.normSq_nonneg
  have b : 0 ≤ ∑ j, c19Weight j * ((wt (area (row x) i - area (row x) (nb i j)) +
      wt (area (probe x) i - area (probe x) (nb i j)))/722 + wt (x.c (nb i j)-x.c i)/2) := by
    exact Finset.sum_nonneg fun j _ => mul_nonneg (weight_pos j).le
      (add_nonneg (div_nonneg (add_nonneg (z _) (z _)) (by norm_num)) (div_nonneg (z _) (by norm_num)))
  apply le_trans _ (le_add_of_nonneg_right b)
  apply add_le_add
  · rw [show (361/2:ℝ)*wt (y.p i-x.p i) = wt (y.p i-x.p i)/(2*(1/19:ℝ)^2) by ring]
    exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right (z _)).trans
      (le_add_of_nonneg_right (z _))) (by norm_num)
  · apply le_trans _ (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num)))
    apply le_trans _ (le_add_of_nonneg_left (div_nonneg (by positivity) (by norm_num)))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (z _)) (z _)) (by norm_num)

theorem paid (d s n x y) : 0 ≤ bill d s n x y := by
  unfold bill
  apply le_trans _ (lowerEnergy _ _ _)
  have z : ∀ a : ℂ, 0 ≤ wt a := Complex.normSq_nonneg
  exact add_nonneg (mul_nonneg (by norm_num) (z _)) (div_nonneg (mul_nonneg (z _) (z _)) (by norm_num))

theorem loc {x : ℤ} (a : x = 0 ∨ x = -1) : inside 1 (site x 0) := by
  intro i;rcases a with rfl|rfl <;> fin_cases i <;> norm_num [site]

theorem active (d s n) {x : ℤ} (a : x = 0 ∨ x = -1) (b : 1+n ≤ d) :
    (scene d s n).p (site x 0) = (lineAt s n).p x ∧
    (scene d s n).c (site x 0) = (lineAt s n).a x := by
  have v : EqualAt (scene d s n) (weave moving (lineAt s n)) (site x 0) :=
    core d moving _ _ n b (loc a)
  rw [v.1,v.2.2]
  simp [weave,waveRow,sheet,site,fac,mask,moving,twist,Compact.standing,Compact.travel]

attribute [local irreducible] base point
theorem powered {x : ℤ} (a : x = 0 ∨ x = -1) :
    7 ≤ 10*wt ((lineAt true 2).p x) := by
  have z : 7*(base 3)^2 ≤ 10*((point true 2).p x).mag := by
    rcases a with rfl|rfl
    · exact powerN.1
    · exact powerN.2
  have g : 7*(base 3:ℝ)^2 ≤ 10*(((point true 2).p x).mag:ℝ) := by exact_mod_cast z
  rw [WakeTest.Budget.norm_enc (point_ok true 2 |>.p x)] at g
  have p : 0 < (base 3:ℝ)^2 := by have := positive 3;positivity
  apply (mul_le_mul_iff_left₀ p).mp
  linarith only [g]

theorem expense (d) (hd : 5 ≤ d) {x : ℤ} (a : x = 0 ∨ x = -1) :
    110 ≤ bill d true 2 x 0 := by
  have v := active d true 2 a (by omega)
  have c : 324*(base 3)^2 ≤ ((point true 2).a x).mag := by
    rcases a with rfl|rfl
    · exact edge2.1.1.1
    · exact edge2.2.1.1
  have j : 324*(base 3:ℝ)^2 ≤ (((point true 2).a x).mag:ℝ) := by exact_mod_cast c
  rw [WakeTest.Budget.norm_enc (point_ok true 2 |>.a x)] at j
  have p : 0 < (base 3:ℝ)^2 := by have := positive 3;positivity
  have k : 324 ≤ wt ((lineAt true 2).a x) := by
    apply (mul_le_mul_iff_left₀ p).mp
    linarith only [j]
  unfold bill
  apply le_trans _ (lowerEnergy _ _ _)
  rw [v.2,v.1]
  have f := powered a
  have t := mul_le_mul k f (by norm_num) ((by norm_num : (0:ℝ) ≤ 324).trans k)
  have z : ∀ u : ℂ, 0 ≤ wt u := Complex.normSq_nonneg
  linarith only [t,z ((scene d true (2+1)).p (site x 0) - (lineAt true 2).p x)]

theorem at_node (d s) (hd : 5 ≤ d) {x : ℤ} (a : x = 0 ∨ x = -1) :
    361/2 ≤ bill d s 0 x 0 := by
  unfold bill
  apply le_trans _ (lowerEnergy _ _ _)
  rw [(active d s 0 a (by omega)).1,(active d s 1 a (by omega)).1]
  change _ ≤ 361/2*wt ((back s).p x-(node s).p x) + _
  rw [restored,(same_pair s).1]
  rcases a with rfl|rfl <;> norm_num [cloud,wt,lineAt,bands,node]

attribute [local irreducible] bill projection
set_option maxHeartbeats 800000 in
theorem enough (d) (hd : 5 ≤ d) :
    (∀ s, 361 ≤ cost d s 0) ∧ projection 2 < cost d true 2 := by
  constructor
  · intro s
    unfold cost
    linarith only [at_node d s hd (x := 0) (Or.inl rfl),at_node d s hd (x := -1) (Or.inr rfl),
      paid d s 0 0 1,paid d s 0 (-1) 1]
  · unfold cost
    linarith only [expense d hd (x := 0) (Or.inl rfl),expense d hd (x := -1) (Or.inr rfl),
      paid d true 2 0 1,paid d true 2 (-1) 1,under 2 (by decide)]

end Dent.Reload
