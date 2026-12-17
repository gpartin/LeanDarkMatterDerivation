/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Transfer

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


def k := 6*h^2*(2/361)
def depth (x y t : ℝ) := x - h^2*t^2*(x+2/361*(12*x-6*y))
def contrast (d : ProfileData) := (1+24/361)*(d.b^2-d.a^2)-d.m

variable (d : ProfileData) (t : ℝ)
theorem a2 : plasma d t 0 = depth d.a d.b t := by
  norm_num [plasma,level,curvature,field,amp,depth]; ring
theorem b2 : plasma d t 1 = depth d.b d.a t := by
  norm_num [plasma,level,curvature,field,amp,depth]; ring

theorem slope : disp d t 1 - disp d t 0 = -h^2*t*contrast d := by
  norm_num [disp,level,curvature,field,amp,contrast,load]
  ring

theorem central_flux : J d t 0 =
    -(k*h^2*t^2*depth d.a d.b t*depth d.b d.a t*contrast d) := by
  rw [J_formula,zero_add,a2,b2]
  rw [show amp t 0 = t by simp [amp], show amp t 1 = t by simp [amp],← sub_mul,slope]
  unfold k; ring

theorem left_flux : J d t (-1) = -(k^2*t^2*d.a*d.b^2*depth d.a d.b t) := by
  rw [J_formula,neg_add_cancel,a2]
  norm_num [plasma,level,curvature,field,amp,disp,load,k]
  ring

theorem right_flux : J d t 1 = k^2*t^2*d.b*d.a^2*depth d.b d.a t := by
  rw [J_formula,b2]
  norm_num [plasma,level,curvature,field,amp,disp,load,k]
  ring

theorem flanks : J d t (-1) + J d t 1 =
    -(k^3*t^4*d.a*d.b*(d.b^2-d.a^2)) := by
  rw [left_flux,right_flux]; unfold depth k; ring

theorem deeper : 0 < contrast exampleData := by
  norm_num [contrast,exampleData,fill,inner,lift]

theorem remains {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (small : t ≤ 1) :
    0 < depth x y t := by
  unfold depth h
  have l := mul_le_mul_of_nonneg_right (show t^2 ≤ 1 from by nlinarith) hx.le
  have w := mul_nonneg (sq_nonneg t) hy.le
  linarith

theorem into_sheet (gap : 0 < contrast d) (ht : 0 < t) (small : t ≤ 1) :
    J d t 0 < 0 ∧ J d t (-1) + J d t 1 < 0 := by
  have ha := d.inside
  have hb := ha.trans d.deep
  have u := remains t ha hb ht small
  have v := remains t hb ha ht small
  have g : 0 < d.b^2-d.a^2 := by nlinarith [d.deep]
  rw [central_flux,flanks]
  unfold k h
  constructor <;> exact neg_neg_of_pos (by positivity)

end Dent.Sheets
