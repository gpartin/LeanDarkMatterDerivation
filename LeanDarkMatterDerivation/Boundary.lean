/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Intensity

noncomputable section
namespace Dent.Inference.Region
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter V37WeakSourceBalance
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology


abbrev Patch := Finset Dent.Site
abbrev Deficit := Dent.Site → ℝ
abbrev Bond := Dent.Site × C19Neighbor

def enclosed (A : Patch) (d : Deficit) := ∑ i ∈ A, decode d i
def flux (d : Deficit) (e : Bond) :=
  c19Weight e.2 * (d e.1 - d (nb e.1 e.2))

def back (e : Bond) : Bond := (nb e.1 e.2, c19Reverse e.2)

theorem twice (e : Bond) : back (back e) = e := by
  have k : ∀ j, c19Reverse (c19Reverse j) = j := LeanDirac.c19_reverse_involutive
  simp [back, nb, infiniteGeometry.neighbor_reverse,k]

theorem opp (d : Deficit) (e : Bond) : flux d (back e) = -flux d e := by
  have k : ∀ j, c19Weight (c19Reverse j) = c19Weight j := LeanDirac.c19_reverse_weight
  simp only [flux,back,nb,infiniteGeometry.neighbor_reverse,k]
  ring

def internal (A : Patch) :=
  (A ×ˢ (Finset.univ : Finset C19Neighbor)).filter fun e => (back e).1 ∈ A

theorem inside (A : Patch) (e : Bond) (he : e ∈ internal A) : back e ∈ internal A := by
  simp only [internal, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
    twice] at he ⊢
  exact he.symm

theorem cancel (A : Patch) (d : Deficit) : ∑ e ∈ internal A, flux d e = 0 := by
  have g : ∑ e ∈ internal A, flux d e = ∑ e ∈ internal A, -flux d e := by
    exact Finset.sum_bij' (fun e _ => back e) (fun e _ => back e) (inside A) (inside A)
      (fun e _ => twice e) (fun e _ => twice e) (fun e _ => by rw [opp,neg_neg])
  rw [Finset.sum_neg_distrib] at g
  linarith

def crossing (A : Patch) (d : Deficit) (i : Dent.Site) :=
  ∑ k, if nb i k ∈ A then 0 else c19Weight k * (d i - d (nb i k))

theorem boundary (A : Patch) (d : Deficit) :
    enclosed A d = 2*D * ∑ i ∈ A, crossing A d i := by
  have k := cancel A d
  rw [internal,Finset.sum_filter,Finset.sum_product] at k
  simp only [back,flux] at k
  have u : enclosed A d =
      2*D * ∑ i ∈ A, ∑ j, c19Weight j * (d i - d (nb i j)) := by
    simp only [enclosed, decode, FlatClock.L,radialLaplacian,normalizedWeight,nb,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [u]
  congr 1
  rw [← zero_add (∑ i ∈ A, crossing A d i),← k,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crossing,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by by_cases t : nb i j ∈ A <;> simp [t]

theorem flat_cut (A : Patch) (d : Deficit)
    (hcut : ∀ i ∈ A, ∀ j, nb i j ∉ A → d i = d (nb i j)) : enclosed A d = 0 := by
  rw [boundary]
  suffices t : ∀ i ∈ A, crossing A d i = 0 by rw [Finset.sum_eq_zero t,mul_zero]
  intro i hi
  apply Finset.sum_eq_zero
  intro j _
  split
  · rfl
  · rename_i hj; rw [hcut i hi j hj,sub_self,mul_zero]

end Dent.Inference.Region
