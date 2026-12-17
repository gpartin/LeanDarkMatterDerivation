/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Collective

noncomputable section
namespace Dent.Inference.Region
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter V37WeakSourceBalance
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology


def edge (i : Dent.Site) :=
  ∑ j : C19Neighbor, if nb i j ∈ ball then (0 : ℝ) else c19Weight j
def localX (q s : ℝ) (i : Dent.Site) := shift q (if i ∈ ball then s else 0)
def position (i : Dent.Site) :=
  if i ∈ ball then -edge i else 24-edge i

def live (q s : ℝ) := whole ball q s

theorem chi2 (q s i) :
    (live q s 2).c i = (r:ℂ)*(z-localX q s i) := by
  rw [live,(shared ball q s i).1]
  simp [after,localX,mark]

theorem psi2 (q s i) : (live q s 2).p i = P*wave := (shared ball q s i).2

theorem step3 (q s) : live q s 3 = advance (live q s 1) (live q s 2) := by
  unfold live whole; simp only [stream]

theorem lag (q s i) : lap (live q s 2).c i =
    ((position i : ℝ):ℂ)*((r:ℂ)*shift q s) := by
  have sub (j) :
      (c19Weight j:ℂ)*((live q s 2).c i-(live q s 2).c (nb i j)) =
      (((if i ∈ ball then (0:ℝ) else c19Weight j) -
      (if nb i j ∈ ball then 0 else c19Weight j):ℝ):ℂ)*((r:ℂ)*shift q s) := by
    rw [chi2,chi2]; unfold localX
    by_cases b : i ∈ ball <;> by_cases t : nb i j ∈ ball <;>
      simp [b,t,shift0] <;> ring_nf
    simp
  change ∑ j, (c19Weight j:ℂ)*((live q s 2).c i-(live q s 2).c (nb i j)) = _
  simp only [sub,← Finset.sum_mul,← Complex.ofReal_sum,Finset.sum_sub_distrib]
  by_cases b : i ∈ ball <;> simp [b,position,edge,total_weight]

def T (m x : ℝ) := 1+(V x-2*m*h^2)*x

theorem kick3 (q s i) (hi : i ∈ ball) :
    (live q s 3).c i - (live q s 2).c i =
      (r:ℂ)*((V (shift q s):ℂ)*z-T (edge i) (shift q s)) := by
  rw [step3]
  simp only [advance,lag,position,hi,ite_true,chi2,localX,psi2,wpP,wc,
    show (live q s 1).c i = r from rfl,T,V,Y]
  push_cast;ring

theorem edge_center : edge O = 0 := by simp [edge,member]
theorem edge_rim (j : C19Neighbor) : edge (nb O j) = if j.val < 6 then 10 else 15 :=
  outward j

theorem bounds_edge (i) : 0 ≤ edge i ∧ edge i ≤ 24 := by
  have nw (j) : 0 ≤ c19Weight j := by unfold c19Weight;split <;>norm_num
  constructor
  · exact Finset.sum_nonneg fun j _ => by split <;> simp [nw]
  · rw [← total_weight]
    exact Finset.sum_le_sum fun j _ => by split <;> simp [nw]

end Dent.Inference.Region
