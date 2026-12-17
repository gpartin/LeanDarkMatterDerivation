/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Shell

noncomputable section
namespace Dent.Inference.Region
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter V37WeakSourceBalance
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology


def load3 (q s : ℝ) (i : Dent.Site) : ℝ :=
  1 - V37CycleClockLoad.clock (state (path q s 3)) i / (χref/19)

theorem third (q s) : path q s 3 = advance (hit q s) (after q s) := by
  change path q s (1+2) = _
  have t (n) : path q s (n+2) = advance (path q s n) (path q s (n+1)) := by rw [path,stream]
  rw [t,release];rfl

theorem unhit (q s i) (hi : i ≠ O) : (after q s).c i = r*z := by
  simp [after,mark,hi,shift0]

theorem inlap (q s) (d : C19Neighbor) :
    lap (after q s).c (nb O d) = (c19Weight d:ℂ) * (r*shift q s) := by
  let i := nb O d
  have rev : c19Weight (c19Reverse d) = c19Weight d := LeanDirac.c19_reverse_weight d
  have back : nb i (c19Reverse d) = O := infiniteGeometry.neighbor_reverse O d
  have zz (k) (hk : k ≠ c19Reverse d) : nb i k ≠ O :=
    fun e => hk (Point.nb_unique _ (e.trans back.symm))
  change ∑ j, (c19Weight j:ℂ)*((after q s).c i-(after q s).c (nb i j)) = _
  rw [Finset.sum_eq_single_of_mem (c19Reverse d) (Finset.mem_univ _) (by
    intro k _ hk
    rw [unhit q s i (face0 d),unhit q s _ (zz k hk)]
    ring),back,unhit q s i (face0 d),rev]
  simp only [after,mark,ite_true]; ring

theorem outlap (q s i) (hi : i ∉ ball) : lap (after q s).c i = 0 := by
  have j0 : i ≠ O := by rintro rfl; exact hi here
  have j1 (d) : nb i d ≠ O := by
    intro e
    have a : nb (nb i d) (c19Reverse d) = i := infiniteGeometry.neighbor_reverse i d
    rw [e] at a
    exact hi (a ▸ member _)
  change ∑ j, (c19Weight j:ℂ)*((after q s).c i-(after q s).c (nb i j)) = _
  exact Finset.sum_eq_zero fun k _ => by rw [unhit _ _ _ j0,unhit _ _ _ (j1 k)];ring

theorem zsq : z^2 = ((2-h^2*K:ℝ):ℂ)*z-1 := by
  have u : star z*z = 1 := by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,← wt,wz,Complex.ofReal_one]
  rw [← phase]
  linear_combination -u

theorem transmitted (q s i) (hi : i ≠ O) (m : ℝ)
    (g : lap (after q s).c i = (m:ℂ)*(r*shift q s)) :
    (path q s 3).c i = (r:ℂ)*(z^2-((2*h^2*m*shift q s:ℝ):ℂ)) := by
  rw [third]
  simp only [advance,unhit _ _ _ hi,g]
  have e : wt ((r:ℂ)*z) = r^2 := by rw [wt,Complex.normSq_mul,Complex.normSq_ofReal,← wt,wz];ring
  rw [e,show wt ((after q s).p i) = bath from wpP,zsq,show K = bath+w (r^2) by rfl]
  simp only [hit];push_cast;ring

def cosine := 2*b^2-1

theorem normZ : wt (z^2) = 1 := by rw [wt,map_pow,← wt,wz,one_pow]

theorem cosZ : (z^2).re = cosine := by
  rw [zsq,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,show z.re = b by rfl]
  unfold cosine b;ring

def signal (m q s : ℝ) :=
  let u := 2*h^2*m*shift q s
  1 - Real.sqrt (1-2*u*cosine+u^2)

theorem measured3 (q s i) (hi : i ≠ O) (m : ℝ)
    (g : lap (after q s).c i = (m:ℂ)*(r*shift q s)) :
    load3 q s i = signal m q s := by
  have k (t : ℝ) : wt ((r:ℂ)*(z^2-t)) = r^2*(1-2*t*cosine+t^2) := by
    have a := norm_sub (z^2) normZ 1 t
    rw [Complex.ofReal_one,one_mul,one_pow,cosZ,mul_one] at a
    rw [wt,Complex.normSq_mul,Complex.normSq_ofReal,← wt,a];ring
  change 1 - Real.sqrt (density (cz ((path q s 3).c i)))/19/(χref/19) = _
  rw [den_c,transmitted _ _ _ hi m g,k,Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq (by unfold r;norm_num)]
  unfold signal r
  norm_num; ring

theorem shell3 (q s j) : load3 q s (nb O j) = signal (c19Weight j) q s :=
  measured3 q s _ (face0 j) _ (inlap q s j)

theorem beyond (q s i) (hi : i ∉ ball) : load3 q s i = 0 := by
  have ne : i ≠ O := by rintro rfl; exact hi here
  rw [measured3 q s i ne 0 (by rw [outlap _ _ _ hi];simp)]
  simp [signal]

theorem enclosed3 (q s) : enclosed ball (load3 q s) =
    2*D*(60*signal 2 q s + 180*signal 1 q s) := by
  rw [emitted _ (beyond q s)]
  simp only [shell3]
  congr 1
  norm_num [Fin.sum_univ_succ,c19Weight]
  ring

end Dent.Inference.Region
