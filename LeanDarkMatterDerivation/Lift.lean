/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.SpatialRow

noncomputable section
namespace Dent.Spatial
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

theorem scalar_step (x y : Slice) (i : Site) :
    let p := y.p i
    let z := (advance 0 x y).p i
    361*z.re = 361*(p.re - (x.p i).re) - 2*(lap y.p i).re ∧
    361*z.im = 361*(p.im - (x.p i).im) - 2*(lap y.p i).im ∧
    ((advance 0 x y).c i).re = 2*(y.c i).re - (x.c i).re - 2/361 * (lap y.c i).re -
      (p.re*(2*p.re-(x.p i).re-z.re) + p.im*(2*p.im-(x.p i).im-z.im))/19 := by
  obtain ⟨a,b⟩ := complex_rows x y i
  refine ⟨?_,?_,?_⟩
  · simpa [Complex.mul_re] using congrArg Complex.re a
  · simpa [Complex.mul_im] using congrArg Complex.im a
  · rw [b]
    norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]

/-- Project both material quadratures through one C19 neighbourhood. -/
theorem materialLaplacian {r n : ℕ} {y : Slice} {v : Col} {i : Site}
    (hi : inside r i) (hy : holds y n (r + 1) v) :
    (lap y.p i).re = line (A v.u) i ∧ (lap y.p i).im = line (A v.v) i := by
  constructor
  · have t := lift_lap hi y.p (line v.u) 1 Complex.reLm
      (fun j e => by rw [one_mul]; exact (hy j e).1)
    rw [one_mul, line_lap] at t
    exact t
  · have t := lift_lap hi y.p (line v.v) 1 Complex.imLm
      (fun j e => by rw [one_mul]; exact (hy j e).2.1)
    rw [one_mul, line_lap] at t
    exact t

theorem lift {r n : ℕ} {x y : Slice} {u v w : Col}
    (hx : holds x n r u) (hy : holds y (n+1) (r+1) v)
    (cu : ∀ j, goodP u.u v.u w.u j) (cv : ∀ j, goodP u.v v.v w.v j)
    (cd : ∀ j k, goodD n u v w j k) :
    holds (advance 0 x y) (n+2) r w := by
  intro i hi
  obtain ⟨pr, pi⟩ := materialLaplacian hi hy
  have pc : -(38*361^(n+1))*(lap y.c i).re = pairs (B v.f) i := by
    have t := lift_lap hi y.c (pairs v.f) (-(38*361^(n+1))) Complex.reLm
      (fun j e => by rw [neg_mul]; exact neg_eq_iff_eq_neg.mpr (hy j e).2.2)
    rw [pair_lap] at t
    exact t
  obtain ⟨xp,xq,xc⟩ := hx i hi
  obtain ⟨yp,yq,yc⟩ := hy i (inc hi (by omega))
  obtain ⟨a,b,c⟩ := scalar_step x y i
  rw [xp,yp,pr] at a
  rw [xq,yq,pi] at b
  have zp := mul_left_cancel₀ (by norm_num : (361:ℝ) ≠ 0) (a.trans (certP cu i).symm)
  have zq := mul_left_cancel₀ (by norm_num : (361:ℝ) ≠ 0) (b.trans (certP cv i).symm)
  refine ⟨zp,zq,?_⟩
  rw [xp,xq,yp,yq,zp,zq] at c
  rw [c,certD cd]
  simp only [pow_succ] at xc yc pc ⊢
  linear_combination 722*yc - 361^2*xc + 2*pc

end Dent.Spatial
