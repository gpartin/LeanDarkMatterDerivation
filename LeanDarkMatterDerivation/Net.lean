/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Inward

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


variable (d : ProfileData) (t : ℝ)
def station (x : ℤ) : Site := ![x,0,0]
def Q (x : ℤ) := after d t (station x)

theorem counts (x : ℤ) :
    Q d t x = amp t x ^ 2 + J d t (x + -1) - J d t x := transport d t (station x)

theorem outside (i : Site) (hx : i 0 < -1 ∨ 2 < i 0) : after d t i = 0 := by
  rw [transport,off d t _ (by omega),off d t _ (by omega),amp,ite_eq_right (by omega)]
  ring

def moment := -Q d t (-1) + Q d t 1 + 2*Q d t 2

theorem account :
    Q d t (-1) + Q d t 0 = t^2 - J d t 0 ∧
    Q d t 1 + Q d t 2 = t^2 + J d t 0 ∧
    moment d t = t^2 + J d t 0 + (J d t (-1) + J d t 1) := by
  simp only [moment,counts]
  norm_num [amp,off d t (-2) (by decide),off d t 2 (by decide)]
  constructor <;> ring

theorem incoming (g : 0 < contrast d) (ht : 0 < t) (small : t ≤ 1) :
    t^2 < Q d t (-1) + Q d t 0 ∧
    Q d t 1 + Q d t 2 < t^2 ∧
    (Q d t (-1) + Q d t 0) + (Q d t 1 + Q d t 2) = 2*t^2 ∧
    moment d t / (2*t^2) < 1/2 := by
  obtain ⟨j,f⟩ := into_sheet d t g ht small
  obtain ⟨l,r,m⟩ := account d t
  rw [l,r,m]
  refine ⟨by linarith,by linarith,by ring,?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < 2*t^2)]
  linarith only [j,f]

theorem in_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (bx : x ≤ 19) (by' : y ≤ 19)
    (ht : 0 < t) (small : t ≤ 1) : depth x y t < 20 := by
  unfold depth h
  have u : t^2*y ≤ 19 := le_trans (mul_le_of_le_one_left hy.le (by nlinarith)) by'
  linarith [mul_nonneg (sq_nonneg t) hx.le]

theorem weights (gap : 0 < contrast d) (ht : 0 < t) (small : t ≤ 1) :
    0 < Q d t (-1) ∧ 0 < Q d t 0 ∧ 0 < Q d t 1 ∧ 0 < Q d t 2 := by
  have a := d.inside
  have b := a.trans d.deep
  have aa := d.deep.trans d.low
  have bb := d.low
  have u := remains t a b ht small
  have v := remains t b a ht small
  have u' := in_bounds t a b aa.le bb.le ht small
  have v' := in_bounds t b a bb.le aa.le ht small
  have g : contrast d < 400 := by
    unfold contrast
    nlinarith [d.loaded]
  have kp : 0 < k := by unfold k h;norm_num
  have margin : (0:ℝ) < t^2/2 := by positivity
  have j := (into_sheet d t gap ht small).1
  have l : -(t^2/2) < J d t (-1) ∧ J d t (-1) < 0 := by
    rw [left_flux]
    refine ⟨neg_lt_neg ?_,neg_neg_of_pos (by positivity)⟩
    calc
      _ ≤ k^2*t^2*19*19^2*20 := by gcongr
      _ < _ := by unfold k h; linarith
  have r : 0 < J d t 1 ∧ J d t 1 < t^2/2 := by
    rw [right_flux]
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ k^2*t^2*19*19^2*20 := by gcongr
      _ < _ := by unfold k h; linarith
  have z : -(t^2/2) < J d t 0 := by
    rw [central_flux]
    apply neg_lt_neg
    calc
      _ ≤ k*h^2*t^2*20*20*400 := by gcongr
      _ < _ := by unfold k h; linarith
  simp only [counts]
  norm_num [amp,off d t (-2) (by decide),off d t 2 (by decide)]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [l,r,j,z,margin]

end Dent.Sheets
