/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.PlaneResult

noncomputable section
namespace Dent.WakeTest
open Dent.Ring.Return
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


/-- Correlations of the advanced fields with the outside sample first. -/
def substrate (s : Duo) (i j : Site) := star (s.c j) * s.c i
def material (s : Duo) (i j : Site) := star (s.u j) * s.u i
def drive (s : Duo) (i j : Site) :=
  (substrate s i j).re * (-(material s i j).im) -
    (substrate s i j).im * (material s i j).re

theorem split_current (s : Duo) (i : Site) (j : C19Neighbor) :
    -outflux h (probe s) i j =
      h^2*(2/361)*c19Weight j*drive s i (nb i j) := by
  have r : star (area (probe s) (nb i j)) * area (probe s) i =
      substrate s i (nb i j) * material s i (nb i j) := by
    simp only [area,probe,star_mul,substrate,material]; ring
  rw [outflux,r,Complex.mul_im,drive]; ring

/-- Necessary and sufficient for instantaneous gain at any site, with
every incident bond, arbitrary phases, carrier and probe backreaction. -/
theorem gain_iff (x y : Duo) (i : Site) :
    count y (tick x y) i < count (tick x y) (tick y (tick x y)) i ↔
      0 < ∑ j, c19Weight j * drive (tick x y) i (nb i j) := by
  have a := tracer_balance y (tick x y) i
  have b : -(∑ j, outflux h (probe (tick x y)) i j) =
      h^2*(2/361)*(∑ j, c19Weight j * drive (tick x y) i (nb i j)) := by
    rw [← Finset.sum_neg_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [split_current,mul_assoc]
  rw [← a] at b
  rw [← sub_pos,← neg_sub,b,mul_pos_iff_of_pos_left (show 0 < h^2*(2/361) by unfold h; norm_num)]

/-- For an in-phase pair, this combines the local source load and the
difference in χ density with the actual difference in area curvature. -/
def contrastAt (y : Duo) (i j : Site) (t : ℝ) :=
  t * (wt (y.c j) - wt (y.c i) - (wt (y.p i) - wt (y.p j))) +
  2/361 * ((star (y.c j)*lap (area (probe y)) j).re -
    (star (y.c i)*lap (area (probe y)) i).re)

theorem response (x y : Duo) (i j : Site) (t : ℝ)
    (a : y.u i = t) (b : y.u j = t) (o : (x.u i).re = (x.u j).re) :
    ((tick x y).u i).re - ((tick x y).u j).re = h^2*contrastAt y i j t := by
  have r (k : Site) (e : y.u k = t) : ((tick x y).u k).re =
      2*t - (x.u k).re - h^2*((wt (y.c k)+wt (y.u k)+wt (y.p k))*t +
        2/361*(star (y.c k)*lap (area (probe y)) k).re) := by
    simp only [tick,right,ap,probe,e]
    norm_num [Complex.mul_re,Complex.mul_im,h,Complex.div_re,Complex.div_im,Complex.normSq_apply]; ring
  rw [r i a,r j b,a,b,o,contrastAt];ring

theorem sign_rule (x y : Duo) (i : Site) (j : C19Neighbor) (t : ℝ)
    (a : y.u i = t) (b : y.u (nb i j) = t) (o : (x.u i).re = (x.u (nb i j)).re)
    (r : (substrate (tick x y) i (nb i j)).im = 0)
    (p : 0 < (substrate (tick x y) i (nb i j)).re)
    (m : ((tick x y).u i).im = ((tick x y).u (nb i j)).im)
    (v : 0 < ((tick x y).u i).im) :
    0 < -outflux h (probe (tick x y)) i j ↔ 0 < contrastAt y i (nb i j) t := by
  have w : 0 < h^2*(2/361)*c19Weight j := by
    unfold h c19Weight;split <;> norm_num
  have q : -(material (tick x y) i (nb i j)).im =
      ((tick x y).u i).im * (h^2 * contrastAt y i (nb i j) t) := by
    rw [← response x y _ _ t a b o]
    simp [material,Complex.mul_im,m]; ring
  rw [split_current,drive,r,zero_mul,sub_zero,q,mul_pos_iff_of_pos_left w,
    mul_pos_iff_of_pos_left p,mul_pos_iff_of_pos_left v,
    mul_pos_iff_of_pos_left (show 0 < h^2 by unfold h;norm_num)]

/-- Isolated equal pair: the reciprocal cross term has the same real part
at both ends, leaving the C19 diagonal 2*24 in the threshold. -/
theorem pair_threshold (y : Duo) (i j : Site) (t w : ℝ)
    (l : lap (area (probe y)) i = 24*(y.c i*t)-w*(y.c j*t))
    (r : lap (area (probe y)) j = 24*(y.c j*t)-w*(y.c i*t)) :
    contrastAt y i j t = t*((409/361)*(wt (y.c j)-wt (y.c i)) -
      (wt (y.p i)-wt (y.p j))) := by
  rw [contrastAt,l,r]
  norm_num [wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

end Dent.WakeTest
