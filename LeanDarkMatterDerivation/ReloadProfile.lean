/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadCheck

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

def coord (s : Bool) (n : ℕ) (x : ℤ) (o : Bool) :=
  if o then (lineAt s n).b x else (lineAt s n).a x
def magnitude (s n x o) := Real.sqrt (wt (coord s n x o))
def gap (n x o) := magnitude false n x o - magnitude true n x o
def gapSum (n x) := gap n x false + gap n x true
def side (n x y) := gapSum n x - gapSum n y
def projection (n) := 38*6*(side n 0 1 + side n (-1) (-2))

theorem observe (d s n) {r i} (b : r+n ≤ d) (a : inside r i) :
    19 * clock (scene d s n) i =
      magnitude s n (i 0) (decide (i 1 % 2 ≠ 0)) := by
  have z : (scene d s n).c i = (weave moving (lineAt s n)).c i :=
    (core d moving _ _ n b a).2.2
  change 19 * (Real.sqrt (density (cz _)) / 19) = _
  rw [den_c,z]
  by_cases hi : i 1 % 2 = 0 <;>
    simp [magnitude,coord,weave,sheet,hi] <;> ring

theorem slab_sum (u v : Profile) :
    spring u v (-1) + spring v u (-1) + spring u v 0 + spring v u 0 =
      6*((u 0+v 0)-(u 1+v 1)+(u (-1)+v (-1)-(u (-2)+v (-2)))) := by
  norm_num [Rows.spring,sides];ring

theorem signed_boundary (n) :
    let u := fun x => (gap n x false : ℂ)
    let v := fun x => (gap n x true : ℂ)
    (projection n : ℂ) = 38 * (lap (sheet u v) ![-1,0,0] +
      lap (sheet u v) ![-1,1,0] + lap (sheet u v) ![0,0,0] +
      lap (sheet u v) ![0,1,0]) := by
  dsimp only
  simp only [lap_sheet,sheet,Matrix.cons_val_zero,Matrix.cons_val_one,
    show (0:ℤ)%2 = 0 by decide,show (1:ℤ)%2 ≠ 0 by decide,ite_true,ite_false]
  rw [slab_sum]
  unfold projection side gapSum
  push_cast;ring

def rangeAt (n x o) (l u : ℤ) :=
  36 ≤ magnitude false n x o + magnitude true n x o ∧
  magnitude false n x o + magnitude true n x o ≤ 40 ∧
  (l:ℝ) ≤ 10*(gap n x o * (magnitude false n x o + magnitude true n x o)) ∧
  10*(gap n x o * (magnitude false n x o + magnitude true n x o)) ≤ (u:ℝ)

attribute [local irreducible] point base lineAt
theorem translate {n x o l u} (a : sideN n x o l u) : rangeAt n x o l u := by
  let g := fun s => if o then (point s n).b x else (point s n).a x
  have eq (s) : ((g s).mag:ℝ) = (base (n+1):ℝ)^2 * magnitude s n x o ^2 := by
    have z : (g s).val = (base (n+1):ℂ)*coord s n x o := by
      cases o
      · exact (point_ok s n).a x
      · exact (point_ok s n).b x
    rw [WakeTest.Budget.norm_enc z,magnitude,wt,Real.sq_sqrt (Complex.normSq_nonneg _)]
  let m := (base (n+1):ℝ)^2
  have pm : 0 < m := by have := positive (n+1);unfold m;positivity
  have h : 324*m ≤ ((g true).mag:ℝ) ∧ ((g true).mag:ℝ) ≤ 400*m ∧
      324*m ≤ ((g false).mag:ℝ) ∧ ((g false).mag:ℝ) ≤ 400*m ∧
      (l:ℝ)*m ≤ 10*(((g false).mag:ℝ)-(g true).mag) ∧
      10*(((g false).mag:ℝ)-(g true).mag) ≤ (u:ℝ)*m := by
    unfold m;exact_mod_cast a
  rw [eq,eq] at h
  have r (s) (lo : 324*m ≤ m*magnitude s n x o ^ 2)
      (hi : m*magnitude s n x o ^ 2 ≤ 400*m) :
      18 ≤ magnitude s n x o ∧ magnitude s n x o ≤ 20 := by
    rw [mul_comm 324] at lo
    rw [mul_comm 400] at hi
    have b := (mul_le_mul_iff_right₀ pm).mp lo
    have c := (mul_le_mul_iff_right₀ pm).mp hi
    have d : 0 ≤ magnitude s n x o := Real.sqrt_nonneg _
    constructor <;> nlinarith
  obtain ⟨i,j,k,t,b,c⟩ := h
  have e := r true i j
  have f := r false k t
  refine ⟨by linarith,by linarith,?_,?_⟩ <;>
    apply (mul_le_mul_iff_left₀ pm).mp <;> unfold gap m <;> unfold m at b c <;>
    linarith only [b,c]

end Dent.Reload
