/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Coefficients

noncomputable section
namespace Dent.Late
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter

/-- Actual radial force components in the initial direction. These are evaluated
on the coupled history, never used to alter it. -/
def bondForce (s : Slice) (i : Site) : ℝ :=
  (-(2/361:ℂ) * star (s.p i) * lap (area s) i - 2*lap s.c i).re
def inward (s : Slice) (i : Site) : ℝ :=
  (wt (s.p i) + 3*(wt (s.c i)-361)^5/19^8)*(s.c i).re
def reduced (t : ℝ) (s : Slice) (i : Site) : ℝ :=
  (wt (s.p i) + 3*t^8*(delta t (s.c i))^5/19^8)*(radius t (s.c i)).re

theorem split_c (s : Slice) (i : Site) :
    (ac s i).re = bondForce s i - inward s i := by
  simp only [ac,bondForce,inward,neg_mul,Complex.sub_re,Complex.neg_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem scale_inward (t : ℝ) (s : Slice) (i : Site) :
    inward (encode t s) i = t^2 * reduced t s i := by
  simp only [inward,reduced,encode,wt_scale,density_scale]
  ring

/-- k = n-1 for a reading at layer n. -/
def impulse (k : ℕ) (f : ℕ → ℝ) :=
  h^2 * ∑ j ∈ Finset.range k, ((k:ℝ)-(j:ℝ)) * f (j+1)

def residual (s : ℕ → Slice) (k : ℕ) (i : Site) :=
  19 - ((s (k+1)).c i).re + impulse k (fun n => bondForce (s n) i)
/- Signed force accounting for arbitrary weak preparations in the transverse sector. -/
namespace Accounting
def history (v : ℕ → ℝ → Slice) (t : ℝ) (n : ℕ) := encode t (v n t)
def direct (v : ℕ → ℝ → Slice) (t : ℝ) (k : ℕ) (i : Site) :=
  impulse k (fun n => reduced t (v n t) i)

variable (v : ℕ → ℝ → Slice)

theorem projected (t : ℝ) (k : ℕ) (i : Site)
    (next : Evolves (history v t)) (f : (history v t 0).c i = 19) (g : (history v t 1).c i = 19) :
    residual (history v t) k i = t^2*direct v t k i := by
  have a := accumulated (q := history v t) next control_evolves i 0 k
  have hc : ac vac i = 0 := by
    have eq : lap vac.c i = 0 := constant_lap _ _
    rw [ac,eq]
    norm_num [vac,wt,Complex.normSq_apply]
  have vc : vac.c i = 19 := rfl
  simp only [gap,memory,force,f,g,vc,hc,sub_zero,sub_self,mul_zero,add_zero,zero_add] at a
  have re := congrArg Complex.re a
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.natCast_re,Complex.natCast_im,
    zero_mul,mul_zero,sub_zero,zero_add] at re
  have ff (j : ℕ) : (ac (history v t j) i).re =
      bondForce (history v t j) i - t^2 * reduced t (v j t) i := by
    rw [split_c]; simp only [history,scale_inward]
  simp only [ff,mul_sub,Finset.sum_sub_distrib] at re
  unfold residual direct impulse
  have pull (j : ℕ) : ((k:ℝ)-j)*(t^2*reduced t (v (j+1) t) i) =
      t^2*(((k:ℝ)-j)*reduced t (v (j+1) t) i) := by ring
  simp only [pull,← Finset.mul_sum] at re
  norm_num at re
  linarith only [re]

theorem direct_cont (smooth : ∀ n, Smooth (v n)) (k : ℕ) (i : Site) : Continuous (fun t => direct v t k i) := by
  have xp (n) : Continuous (fun t => (v n t).p i) := (smooth n i).1
  have xc (n) : Continuous (fun t => (v n t).c i) := (smooth n i).2
  simp only [direct,impulse,reduced,radius,delta,wt,Complex.normSq_apply]
  fun_prop

/-- The initial local load alone gives a positive contribution at every later
reading in the weak coefficient. No assertion of an infinite-time bound. -/
theorem direct_pos (k : ℕ) (hk : 0 < k) (i : Site) (hp : (v 1 0).p i ≠ 0) :
    0 < direct v 0 k i := by
  unfold direct impulse
  apply mul_pos (by unfold h; norm_num)
  apply Finset.sum_pos' _ ⟨0,Finset.mem_range.mpr hk,?_⟩
  · intro j hj
    have hj' : (j:ℝ) < k := by exact_mod_cast Finset.mem_range.mp hj
    have hn := Complex.normSq_nonneg ((v (j+1) 0).p i)
    norm_num [reduced,radius,wt]
    exact mul_nonneg (sub_nonneg.mpr hj'.le) (by positivity)
  · have hn : 0 < Complex.normSq ((v 1 0).p i) := Complex.normSq_pos.mpr hp
    norm_num [reduced,radius,wt]
    positivity

end Accounting

def direct (t : ℝ) (k : ℕ) (i : Site) :=
  impulse k (fun n => reduced t (q n t) i)

theorem projected (t : ℝ) (k : ℕ) (i : Site) :
    residual (story t) k i = t^2*direct t k i := by
  apply Accounting.projected q t k i (next t)
  · simp [Accounting.history,q,solution,init,encode,radius]
  · simp [Accounting.history,q,solution,init,encode,radius]

theorem direct_cont (k : ℕ) (i : Site) : Continuous (fun t => direct t k i) :=
  Accounting.direct_cont q (fun n => continuous_solution _ _ n) k i

theorem direct_pos (k : ℕ) (hk : 0 < k) (i : Site) (hp : (q 1 0).p i ≠ 0) :
    0 < direct 0 k i := Accounting.direct_pos q k hk i hp

end Dent.Late
