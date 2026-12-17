/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Meter

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

def dx := 2*h^2*bath
def dy := r^2*(-2*b*dx)
def du := -h^2*dy
def dv := -h^2*Stage2.slope*dy
def dj := (1-h^2*(bath+w (r^2))-48*h^2)*dx
def u₀ := 1-h^2*(r^2+bath)
def v₀ := 1-h^2*(bath+w (r^2))
def pRate (q : ℝ) := bath*(2*(u₀*a-1)*(du*a-1)+j*2*u₀*(du-q))
def cRate := r^2*(2*v₀*dv-2*(dv+v₀*dj)*b+2*dj)
def eRate (q : ℝ) := (pRate q+cRate)/(2*h^2) +
  (6*(r^2-361)^5*dy/(4*19^8)+dy*bath/2)
def inferredRate := 48*D*b*dx

theorem dShift (q) : HasDerivAt (shift q) dx 0 := by
  have t := hasDerivAt_id' (0:ℝ)
  have k := ((((t.const_add 1).pow 2).add ((t.pow 2).const_mul (j*q^2))).sub_const 1).const_mul (h^2*bath)
  convert k using 1
  · rfl
  unfold dx; ring

theorem dRatio (q) : HasDerivAt (fun s => ratio (shift q s)) (-2*b*dx) 0 := by
  have t := dShift q
  convert ((t.const_mul (2*b)).const_sub 1).add (t.pow 2) using 1
  · rfl
  rw [shift0]; ring

theorem dDecode (q) :
    HasDerivAt (fun s => decode (observed q s) O) inferredRate 0 := by
  have z : ratio (shift q 0) = 1 := by rw [shift0]; unfold ratio; ring
  have k := ((dRatio q).sqrt (by rw [z]; norm_num) |>.const_sub 1).const_mul (48*D)
  simp only [central]
  convert k using 1
  rw [z,Real.sqrt_one]; unfold inferredRate; ring

theorem dY (q) : HasDerivAt (fun s => Y (shift q s)) dy 0 :=
  (dRatio q).const_mul _

theorem dU (q) : HasDerivAt (fun s => U (shift q s)) du 0 := by
  convert (((dY q).add_const bath).const_mul (h^2)).const_sub 1 using 1
  · rfl
  unfold du; ring

theorem yZero (q) : Y (shift q 0) = r^2 := by rw [shift0]; unfold Y ratio; ring

theorem dV (q) : HasDerivAt (fun s => V (shift q s)) dv 0 := by
  have m := ((((dY q).sub_const (19^2)).pow 5).const_mul 3).div_const (19^8)
  convert ((m.const_add bath).const_mul (h^2)).const_sub 1 using 1
  · rfl
  rw [yZero]; unfold dv Stage2.slope r; ring

theorem dJ (q) : HasDerivAt (fun s => J (shift q s)) dj 0 := by
  convert (((dV q).sub_const (48*h^2)).mul (dShift q)).const_add 1 using 1
  · rfl
  rw [V,yZero,shift0,dj]; ring

end Dent.Inference
