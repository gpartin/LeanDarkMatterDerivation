/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.StageFour

noncomputable section
namespace Dent.WakeTest.Scale
open Dent.Ring.Return
open Dent.Sheets hiding field
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G
open Dent.WakeTest.Memory Dent.WakeTest.Budget
open Inference.Region (ball)
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

/-- Force exerted by both components of Ψ on the radial coordinate,
in the normalization of the weak bulk rest mode. -/
def loading (x : Duo) (i : Site) : ℝ :=
  wt (x.c i) * (wt (x.p i) + wt (x.u i)) +
    2/361 * ((star (area (row x) i) * lap (area (row x)) i).re +
      (star (area (probe x) i) * lap (area (probe x)) i).re)

def drive (x y z : Field) (i : Site) : ℝ :=
  -(star (y i) * ((z i - 2*y i + x i) / (h:ℂ)^2 +
    ((3*(wt (y i)-361)^5/19^8 : ℝ):ℂ)*y i + 2*lap y i)).re

theorem live (x y : Duo) (i) :
    drive x.c y.c (tick x y).c i = loading y i := by
  have b : star (y.c i) * (((tick x y).c i - 2*y.c i + x.c i) / (h:ℂ)^2 +
      ((3*(wt (y.c i)-361)^5/19^8 : ℝ):ℂ)*y.c i + 2*lap y.c i) =
      -((wt (y.c i)*(wt (y.p i)+wt (y.u i)) : ℝ):ℂ) -
      (2/361:ℂ)*(star (area (row y) i)*lap (area (row y)) i +
        star (area (probe y) i)*lap (area (probe y)) i) := by
    simp only [tick,reaction,ac,row,probe,h,area,star_mul]
    push_cast
    rw [← Sheets.sq (y.c i)]
    ring
  unfold drive loading
  rw [b]
  simp [Complex.mul_re]
  ring

def response (n : ℕ) :=
  ∑ i ∈ ball, (loading (field true n) i - loading (field false n) i)

theorem live_history (n) (s) (i) :
    drive (field s n).c (field s (n+1)).c (field s (n+2)).c i =
      loading (field s (n+1)) i := by rw [forward s n, live]

/-- Scale by 361 m^4 to keep the signed products exact. -/
def workN (x : Frame) (i : Site) :=
  361*(x.c i).mag*((x.p i).mag+(x.u i).mag) +
    2*(((mixedP x i).bar.mul (diff (mixedP x) i)).x +
      ((mixedU x i).bar.mul (diff (mixedU x) i)).x)

def delta (x : Bool → Frame) := region fun i => workN (x true) i - workN (x false) i

theorem dot (m : ℤ) (a b : G) (z w : ℂ)
    (ha : a.val = (m:ℂ)^2*z) (hb : b.val = (m:ℂ)^2*w) :
    ((a.bar.mul b).x : ℝ) = (m:ℝ)^4*(star z*w).re := by
  change (a.bar.mul b).val.re = _
  rw [times,barred,ha,hb,star_mul,star_pow,star_intCast,
    show star z * (m:ℂ)^2 * ((m:ℂ)^2*w) = ((m:ℝ)^4:ℝ) * (star z*w) by push_cast;ring,
    Complex.re_ofReal_mul]

theorem work_eq {m x v} (a : Represents m x v) (i) :
    (workN x i : ℝ) = 361*(m:ℝ)^4 * loading v i := by
  have p : (mixedP x i).val = (m:ℂ)^2*area (row v) i := by
    rw [mixedP,Ring.Plane.share_id,times,a.c i,a.p i];unfold area row;ring
  have u : (mixedU x i).val = (m:ℂ)^2*area (probe v) i := by
    rw [mixedU,Ring.Plane.share_id,times,a.c i,a.u i];unfold area probe;ring
  unfold workN loading
  push_cast
  rw [dot m _ _ _ _ p (p_lap a i),dot m _ _ _ _ u (u_lap a i),
    norm_enc (a.c i),norm_enc (a.p i),norm_enc (a.u i)]
  ring

theorem difference_eq {n m X} (a : ∀ s, Represents m (X s) (field s n)) :
    (delta X:ℝ) = 361*(m:ℝ)^4 * response n := by
  simp only [delta,region_eq,Int.cast_sub,work_eq (a true),work_eq (a false),
    response,Finset.mul_sum,mul_sub]

end Dent.WakeTest.Scale
