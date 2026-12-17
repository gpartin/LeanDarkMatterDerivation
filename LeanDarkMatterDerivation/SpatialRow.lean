/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Patch

noncomputable section
namespace Dent.Spatial
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

/-- The real part of the χ coefficient suffices because the control is real.
Both quadratures of Ψ enter the quadratic source. -/
structure Col where
  u : Axis
  v : Axis
  f : Pair

def holds (s : Slice) (n r : ℕ) (w : Col) : Prop :=
  ∀ i, inside r i →
    (s.p i).re = line w.u i ∧ (s.p i).im = line w.v i ∧
    38*361^n*(s.c i).re = -(pairs w.f i : ℝ)

def goodP (x y z : Axis) (j : K) : Prop :=
  361*z j = 361*(y j - x j) - 2*A y j

def diff (x y z : Axis) (j : K) := 2*y j - x j - z j
def pol (u v : Axis) (j k : K) :=
  u j*v j + u k*v k + 2*(u j*v k + u k*v j)

def goodD (n : ℕ) (x y z : Col) (j k : K) : Prop :=
  z.f j k = 722*y.f j k - 361^2*x.f j k - 2*B y.f j k +
    361^(n+2) * (pol y.u (diff x.u y.u z.u) j k + pol y.v (diff x.v y.v z.v) j k)

theorem certP {x y z : Axis} (h : ∀ j, goodP x y z j) (i : Site) :
    (361:ℝ)*line z i = 361*((line y i:ℝ) - line x i) - 2*line (A y) i := by
  have e : 361*line z i = 361*(line y i - line x i) - 2*line (A y) i := by
    unfold goodP at h
    unfold line
    linear_combination h (idx i 0) + h (idx i 1) + h (idx i 2)
  exact_mod_cast e

theorem pol_sum (x y z : Axis) (i : Site) :
    pairs (pol y (diff x y z)) i = 2 * line y i * (2*line y i - line x i - line z i) := by
  simp only [pairs,pol,diff,line]; ring

theorem certD {x y z : Col} {n : ℕ} (h : ∀ j k, goodD n x y z j k) (i : Site) :
    (pairs z.f i:ℝ) = 722*pairs y.f i - 361^2*pairs x.f i - 2*pairs (B y.f) i +
      361^(n+2)*(2*(line y.u i:ℝ)*(2*line y.u i-line x.u i-line z.u i) +
        2*(line y.v i:ℝ)*(2*line y.v i-line x.v i-line z.v i)) := by
  have e : pairs z.f i = 722*pairs y.f i - 361^2*pairs x.f i - 2*pairs (B y.f) i +
      361^(n+2)*(pairs (pol y.u (diff x.u y.u z.u)) i +
        pairs (pol y.v (diff x.v y.v z.v)) i) := by
    unfold goodD at h
    unfold pairs
    linear_combination h (idx i 0) (idx i 1) + h (idx i 1) (idx i 2) + h (idx i 2) (idx i 0)
  rw [pol_sum,pol_sum] at e
  exact_mod_cast e

theorem lift_lap {n : ℕ} {i : Site} (hi : inside n i) (F : Field) (g : Site → ℤ)
    (a : ℝ) (proj : ℂ →ₗ[ℝ] ℝ)
    (e : ∀ j, inside (n+1) j → a * proj (F j) = (g j:ℝ)) :
    a * proj (lap F i) = (ZL g i : ℝ) := by
  unfold lap scalarC19Laplacian ZL
  rw [map_sum,Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Complex.real_smul,map_smul,map_sub,smul_eq_mul,mul_left_comm,mul_sub]
  simp only [← show nb i d = infiniteGeometry.neighbor i d from rfl,e i (inc hi (by omega)),
    e _ (outer hi d),Int.cast_mul,Int.cast_sub,c19Weight,apply_ite Int.cast]
  split <;> norm_num

theorem complex_rows (x y : Slice) (i : Site) :
    let p := y.p i
    let z := (advance 0 x y).p i
    361*z = 361*(p - x.p i) - 2*lap y.p i ∧
    (advance 0 x y).c i = 2*y.c i - x.c i - 2/361 * lap y.c i -
      star p*(2*p-x.p i-z)/19 := by
  have pa : lap (product 0 y) i = 19 * lap y.p i := by
    simp only [product,lap,scalarC19Laplacian,radius,Complex.ofReal_zero,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have wn (r : ℂ) : (wt r : ℂ) = star r * r := by
    apply Complex.ext <;> simp [wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
  have w19 : wt 19 = 361 := by norm_num [wt,Complex.normSq_apply]
  simp only [advance,rowP,rowC,pa,radius]
  norm_num [h,w19]
  simp only [wn,Complex.star_def]
  constructor <;> ring

end Dent.Spatial
