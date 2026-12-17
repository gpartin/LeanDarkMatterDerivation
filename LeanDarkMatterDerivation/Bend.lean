/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Record

noncomputable section
namespace Dent.Spatial
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

/-- Second difference of the squared-norm deficit and the projected contribution
of the physical C19 spring. The error includes all phase and norm corrections. -/
def bend (s : ℕ → Slice) (i : Site) :=
  deficit (s 8) i - 2*deficit (s 7) i + deficit (s 6) i
def spring (s : ℕ → Slice) (i : Site) :=
  76*h^2 * (lap (s 7).c i).re
def curvature (i : Site) (t : ℝ) :=
  gain 8 i t - 2*gain 7 i t + gain 6 i t
def coupling (i : Site) (t : ℝ) :=
  76*h^2 * (lap (mode 7 t).c i).re

theorem curve_cont (i) : Continuous (curvature i) :=
  ((gain_cont 8 i).sub ((gain_cont 7 i).const_mul 2)).add (gain_cont 6 i)
theorem coupling_cont (i) : Continuous (coupling i) := by
  have xc (j) := (ms 7 j).2
  unfold coupling
  simp only [lap,scalarC19Laplacian]
  fun_prop

theorem spring_scale' (t i) : spring (path t) i = t^2 * coupling i t := by
  simp only [spring,path,spring_scale,coupling,pow_two,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem bend_scale (t i) : bend (path t) i = t^2*curvature i t := by
  simp only [bend,d_eq,curvature]; ring

theorem acceleration_zero {i} (hi : inside 1 i) :
    curvature i 0 = coupling i 0 := by
  have f : rowC 0 (mode 7 0) i = -2*lap (mode 7 0).c i := by
    simp [rowC,void7 (inc hi (by decide)),wt]
  have e : (mode 8 0).c i = 2*(mode 7 0).c i - (mode 6 0).c i +
      (h:ℂ)^2 * rowC 0 (mode 7 0) i := by
    simp only [mode,solution,advance]
  rw [f] at e
  simp only [curvature,gain,delta,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,e,coupling]
  norm_num [h,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  ring

theorem constants {i : Site} (_hi : inside 1 i) :
    2 * top 7 (rank i) < bottom 8 (rank i) ∧ 0 < bottom 6 (rank i) := by
  simp [top,bottom]
  omega

attribute [local irreducible] path mode Q gain fee deficit charge reference toll curvature coupling
theorem curvature_positive {i} (hi : inside 1 i) : 0 < curvature i 0 := by
  have p := (at_site hi).2.2.2
  have a := (coeff 6 m6 (inc hi (by decide)) p.1).1
  have b := (coeff 7 m7 (inc hi (by decide)) p.2.1).2
  have c := (coeff 8 m8 (inc hi (by decide)) p.2.2).1
  have e : 2*(top 7 (rank i):ℝ) < bottom 8 (rank i) := by exact_mod_cast (constants hi).1
  have f : 0 < (bottom 6 (rank i):ℝ) := by exact_mod_cast (constants hi).2
  unfold curvature
  linarith only [a,b,c,e,f]

theorem mostly_spring {i} (hi : inside 1 i) (M : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
      M*|bend (path t) i - spring (path t) i| < bend (path t) i := by
  have c := curve_cont i
  have z : |curvature i 0 - coupling i 0| = 0 := by rw [acceleration_zero hi,sub_self,abs_zero]
  have b := dominates (c.sub (coupling_cont i)).abs c z (curvature_positive hi) M
  refine b.mono fun t ht hp => ?_
  rw [bend_scale,spring_scale',← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg t)]
  exact ht hp

end Dent.Spatial
