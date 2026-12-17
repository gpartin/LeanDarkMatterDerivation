/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.SharedCut

noncomputable section
namespace Dent.Inference.Region
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter V37WeakSourceBalance
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology


def energyHere (q s : ℝ) (i : Dent.Site) :=
  nativeEnergy (state (live q s 2)) (state (live q s 3)) i

def kinetic (m x : ℝ) := r^2*(V x^2-2*V x*T m x*b+T m x^2)

def cost (m q s : ℝ) :=
  let x := shift q s
  (pk q s x+kinetic m x)/(2*h^2)+well (Y x)+(m/2)*r^2*x^2

theorem patchP (q s i) (hi : i ∈ ball) :
    wt ((live q s 3).p i - (live q s 2).p i) = pk q s (shift q s) := by
  rw [← readP,step3]
  have t : (live q s 1).p i = P * boost q s := by simp [live,whole,stream,hi]
  simp only [advance,psi2,chi2,localX,hi,ite_true,t,hit,after,show mark O s = s by simp [mark]]

theorem patchC (q s i) (hi : i ∈ ball) :
    wt ((live q s 3).c i - (live q s 2).c i) = kinetic (edge i) (shift q s) := by
  rw [kick3 q s i hi,wt,Complex.normSq_mul,Complex.normSq_ofReal,← wt,norm_sub z wz,
    show z.re = b by rfl,kinetic]
  ring

theorem patchSpring (q s i) (hi : i ∈ ball) :
    ∑ d, c19Weight d/2 * wt ((live q s 2).c (nb i d)-(live q s 2).c i) =
      (edge i/2)*r^2*shift q s^2 := by
  unfold edge
  rw [Finset.sum_div,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [chi2,chi2]
  by_cases t : nb i d ∈ ball
  · simp [t,localX,hi,wt]
  · simp only [localX,t,hi,ite_true,ite_false,shift0,Complex.ofReal_zero,sub_zero]
    rw [show (r:ℂ)*z-r*(z-shift q s) = ((r*shift q s:ℝ):ℂ) by push_cast;ring,
      wt,Complex.normSq_ofReal]
    ring

theorem accounted (q s i) (hi : i ∈ ball) : energyHere q s i = cost (edge i) q s := by
  rw [energyHere,bill,patchP q s i hi,patchC q s i hi,patchSpring q s i hi]
  simp only [chi2,localX,hi,ite_true,wc,psi2,wpP,cost,well,Y]

def grand (q s : ℝ) := ∑ i ∈ ball, energyHere q s i

theorem tally (q s) : grand q s = cost 0 q s + 6*cost 10 q s + 12*cost 15 q s := by
  rw [grand,Finset.sum_congr rfl (fun i hi => accounted q s i hi),gather]
  simp only [edge_center,edge_rim]
  norm_num [Fin.sum_univ_succ]
  ring


end Dent.Inference.Region
