/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.DynamicFinite

noncomputable section
namespace Dent.Dynamic
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (EqualAt clip tick_eq inward)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.WakeTest.Scale (beat loading drive live)
open Dent.WakeTest.Budget (measure)

theorem lowerEnergy (x y : Duo) i :
    motion x y i + wt (x.c i)*powerAt x i/2 ≤
    nativeEnergy (fields x) (fields y) i := by
  rw [WakeTest.Budget.transverse]
  have z : ∀ a : ℂ, 0 ≤ wt a := Complex.normSq_nonneg
  have b : 0 ≤ ∑ j, c19Weight j * ((wt (area (row x) i - area (row x) (nb i j)) +
      wt (area (probe x) i - area (probe x) (nb i j)))/722 + wt (x.c (nb i j)-x.c i)/2) := by
    exact Finset.sum_nonneg fun j _ => mul_nonneg (weight_pos j).le
      (add_nonneg (div_nonneg (add_nonneg (z _) (z _)) (by norm_num)) (div_nonneg (z _) (by norm_num)))
  apply le_trans _ (le_add_of_nonneg_right b)
  apply add_le_add
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (z _)) (by positivity)
  · apply le_trans _ (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num)))
    apply le_trans _ (le_add_of_nonneg_left (div_nonneg (by positivity) (by norm_num)))
    exact le_rfl

theorem bound (x y z : Duo) i (a : 324 ≤ wt (y.c i)) :
    2*(observed x y z i - nativeEnergy (fields y) (fields z) i) ≤
      759*powerAt y i - 722*dot x y i := by
  have t : observed x y z i - motion y z i =
      361/2*(3*powerAt y i - 2*dot x y i - powerAt z i) - (powerAt y i)^2 := by
    rw [observed,sample,pair,pair]
    simp [motion,powerAt,dot,h,wt,Complex.normSq_apply,Complex.mul_re];ring
  have g (v : Duo) : 0 ≤ powerAt v i :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  linarith only [t,lowerEnergy y z i,g z,mul_le_mul_of_nonneg_right a (g y),sq_nonneg (powerAt y i)]

open Dent.Reload (scene site lineAt point point_ok)
open Dent.Ring.Return (G)
def allowance (s : Bool) (x : ℤ) :=
  let v := (Reload.table s 1).1
  let w := point s 2
  759*((w.p x).mag + (w.u x).mag) -
    722*(((w.p x).bar.mul (v.p x)).x + ((w.u x).bar.mul (v.u x)).x)

theorem limits :
    allowance true 0 + allowance true (-1) < 0 ∧
    allowance false 0 + allowance false (-1) < 0 := by decide +kernel

theorem height (s : Bool) (x : ℤ) (hx : x = 0 ∨ x = -1) (o : Bool) :
    324 ≤ wt (Reload.coord s 2 x o) := by
  obtain ⟨k,l,_,_⟩ : Reload.bothN 2 x (if x = 0 then 1 else -2) 51 100 := by
    rcases hx with rfl|rfl
    · exact Reload.edge2.1
    · exact Reload.edge2.2
  let g := fun b => if o then (point b 2).b x else (point b 2).a x
  have a : 324*(base 3)^2 ≤ (g s).mag := by
    cases o <;> cases s
    · exact k.2.2.1
    · exact k.1
    · exact l.2.2.1
    · exact l.1
  have q : 324*(base 3:ℝ)^2 ≤ ((g s).mag:ℝ) := by exact_mod_cast a
  have e : (g s).val = (base 3:ℂ)*Reload.coord s 2 x o := by
    cases o
    · exact (point_ok s 2).a x
    · exact (point_ok s 2).b x
  rw [WakeTest.Budget.norm_enc e] at q
  have p : 0 < (base 3:ℝ)^2 := by have := positive 3;positivity
  apply (mul_le_mul_iff_left₀ p).mp
  linarith only [q]

end Dent.Dynamic
