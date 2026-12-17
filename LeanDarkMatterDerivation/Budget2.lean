/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Enclosure

noncomputable section
namespace Dent.Inference.Region
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter V37WeakSourceBalance
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology


/-- The angular part of a comparison, zero for co-directed samples. -/
def angleLoss (c u : ℂ) : ℝ := ‖c‖*‖u‖ - (star c*u).re

theorem angle_nonneg (c u : ℂ) : 0 ≤ angleLoss c u := by
  have m := Complex.re_le_norm (star c*u)
  rw [norm_mul,norm_star] at m
  exact sub_nonneg.mpr m

def dip (x : Slice) (i : Dent.Site) : ℝ := 1 - ‖x.c i‖ / r
def coeff (y : Slice) i := wt (y.p i)+w (wt (y.c i))
def shear (y : Slice) (i : Dent.Site) :=
  ∑ j, c19Weight j * angleLoss (y.c i) (y.c (nb i j))
def turning (x y u : Slice) i :=
  angleLoss (y.c i) (x.c i) + angleLoss (y.c i) (u.c i)

theorem self (c : ℂ) : (star c*c).re = ‖c‖^2 := by
  rw [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem radial_lap (y : Slice) (i : Dent.Site) :
    (star (y.c i)*lap y.c i).re =
    shear y i - r*‖y.c i‖ * ∑ j, c19Weight j*(dip y i - dip y (nb i j)) := by
  simp only [lap,scalarC19Laplacian,← show nb = infiniteGeometry.neighbor from rfl,
    Finset.mul_sum,Complex.re_sum,shear,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul,mul_sub,Complex.sub_re,self]
  unfold angleLoss dip r
  ring

theorem inertial (x y : Slice) (i : Dent.Site) :
    (star (y.c i)*(advance x y).c i).re + (star (y.c i)*x.c i).re =
      (2-h^2*coeff y i)*‖y.c i‖^2 - 2*h^2*(star (y.c i)*lap y.c i).re := by
  have k : star (y.c i)*(advance x y).c i + star (y.c i)*x.c i =
      ((2-h^2*coeff y i : ℝ):ℂ)*(star (y.c i)*y.c i) -
      ((2*h^2:ℝ):ℂ)*(star (y.c i)*lap y.c i) := by
    simp only [advance,coeff];push_cast;ring
  rw [← Complex.add_re,k,Complex.sub_re,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,self]

def forcing (x y u : Slice) i :=
  (h^2*coeff y i*‖y.c i‖^2 + 2*h^2*shear y i - turning x y u i)/(r*‖y.c i‖)

theorem drive (x y : Slice) (i : Dent.Site) (live : y.c i ≠ 0) :
    dip (advance x y) i - 2*dip y i + dip x i +
      (h^2/D)*decode (dip y) i = forcing x y (advance x y) i := by
  have e := inertial x y i
  rw [radial_lap] at e
  have lapid : decode (dip y) i = 2*D*∑ j, c19Weight j*(dip y i-dip y (nb i j)) := by
    simp only [decode,FlatClock.L,radialLaplacian,normalizedWeight,nb,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [lapid,show h^2 / D * (2*D*∑ j, c19Weight j*(dip y i-dip y (nb i j))) =
      2*h^2*(∑ j, c19Weight j*(dip y i-dip y (nb i j))) by
        have hd := background_interior.2.1.ne';field_simp]
  have t : r ≠ 0 := by unfold r; norm_num
  rw [forcing,eq_div_iff (mul_ne_zero t (norm_ne_zero_iff.mpr live))]
  generalize (∑ j, c19Weight j*(dip y i-dip y (nb i j))) = L at e ⊢
  unfold dip turning angleLoss
  rw [show (1-‖(advance x y).c i‖ / r) - 2 * (1-‖y.c i‖ / r) + (1-‖x.c i‖ / r) =
      (2*‖y.c i‖ - ‖x.c i‖ - ‖(advance x y).c i‖)/r by ring]
  rw [add_mul,← mul_assoc,div_mul_cancel₀ _ t]
  linear_combination -e

/-- Incoming material drive and spatial angular mismatch minus temporal turning.
The entire sum is taken on the same history. -/
def totalDrive (A : Patch) (y : ℕ → Slice) n :=
  ∑ i ∈ A, forcing (y n) (y (n+1)) (y (n+2)) i

def speed (A : Patch) (y : ℕ → Slice) n :=
  ∑ i ∈ A, (dip (y (n+1)) i - dip (y n) i)

theorem budget (A : Patch) (y : ℕ → Slice) (n : ℕ)
    (step : y (n+2) = advance (y n) (y (n+1)))
    (live : ∀ i ∈ A, (y (n+1)).c i ≠ 0) :
    speed A y (n+1) - speed A y n + h^2/D*enclosed A (dip (y (n+1))) =
      totalDrive A y n := by
  unfold speed enclosed totalDrive
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show n+1+1 = n+2 by rfl,step]
  linear_combination drive (y n) (y (n+1)) i (live i hi)

theorem sustained (A : Patch) (y : ℕ → Slice) (N : ℕ)
    (step : ∀ n, y (n+2) = advance (y n) (y (n+1)))
    (live : ∀ n < N, ∀ i ∈ A, (y (n+1)).c i ≠ 0) :
    (0 < ∑ n ∈ Finset.range N, enclosed A (dip (y (n+1)))) ↔
      speed A y N - speed A y 0 < ∑ n ∈ Finset.range N, totalDrive A y n := by
  have e := Finset.sum_congr (show Finset.range N = Finset.range N from rfl)
    (fun n hn => budget A y n (step n) (live n (Finset.mem_range.mp hn)))
  rw [Finset.sum_add_distrib,Finset.sum_range_sub,← Finset.mul_sum] at e
  rw [← e,lt_add_iff_pos_right]
  have w : 0 < h^2 / D := div_pos (by unfold h;norm_num) background_interior.2.1
  exact (mul_pos_iff_of_pos_left w).symm

end Dent.Inference.Region
