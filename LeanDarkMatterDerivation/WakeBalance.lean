/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.WakeSupport

noncomputable section
namespace Dent.WakeTest
open Dent.Ring.Return
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


open Dent.Inference.Region (Patch Bond internal back inside twice)
open Dent.Compact (enclosure mem_box)

def half := (enclosure 1).filter (fun i => 0 ≤ i 0)
def held (x : Duo) := ∀ i : Site, 0 ≤ i 0 → i ∉ half → x.u i = 0
def amount (x y : Duo) := ∑ i ∈ half, count x y i

theorem clear_half (i : Site) (h : 0 ≤ i 0) (m : i ∉ half) :
    clearOf i ∧ ∀ j, clearOf (nb i j) := by
  have far : ¬ Late.inside 1 i :=
    fun q => m (Finset.mem_filter.mpr ⟨(mem_box 1 i).mpr q,h⟩)
  have r (j : C19Neighbor) (v : Site) (t : nb i j = v) : nb v (c19Reverse j) = i := by
    rw [← t];exact infiniteGeometry.neighbor_reverse i j
  have a : ∀ j, Late.inside 1 (nb O j) := by unfold Late.inside;decide
  have b : ∀ j, 0 ≤ nb W j 0 → Late.inside 1 (nb W j) := by unfold Late.inside;decide
  constructor
  · exact ⟨fun e => far (e.symm ▸ (show Late.inside 1 O by unfold Late.inside; decide)),
      fun e => far (e.symm ▸ (show Late.inside 1 W by unfold Late.inside;decide))⟩
  · intro j
    constructor
    · intro e
      apply far
      rw [← r j O e]
      exact a _
    · intro e
      apply far
      have p := b (c19Reverse j)
      rw [r j W e] at p
      exact p h

theorem held_now (s l k : Bool) : held (sample s l k) := by
  intro i h m
  exact (quiet s l k _ (clear_half i h m).1).2

theorem held_next (s l k : Bool) : held (next s l k) := by
  intro i h m
  obtain ⟨a,b⟩ := clear_half i h m
  obtain ⟨r,t⟩ := quiet s l k _ a
  exact Ring.Plane.node_zero _ _ _ r t fun j => (quiet s l k _ (b j)).2

theorem internal_zero (s : Duo) :
    ∑ i ∈ half, ∑ j, (if nb i j ∈ half then edge s i j else 0) = 0 := by
  let f (e : Bond) := edge s e.1 e.2
  have r (e : Bond) : f (Inference.Region.back e) = -f e := by
    simp only [f,Inference.Region.back,edge,reverse_flux]
  have a : ∑ e ∈ internal half, f e = ∑ e ∈ internal half, -f e :=
    Finset.sum_bij' (fun e _ => Inference.Region.back e) (fun e _ => Inference.Region.back e) (inside half) (inside half)
      (fun e _ => twice e) (fun e _ => twice e) (fun e _ => by rw [r,neg_neg])
  rw [Finset.sum_neg_distrib,internal,Finset.sum_filter,Finset.sum_product] at a
  change ∑ i ∈ half, ∑ j, (if nb i j ∈ half then edge s i j else 0) =
      -(∑ i ∈ half, ∑ j, (if nb i j ∈ half then edge s i j else 0)) at a
  linarith

def planeEdge (s : Duo) (i : Site) :=
  ∑ j, if c19Coord 0 j = -1 then edge s i j else 0

theorem across (s : Duo) (hi : held s) (i) (m : i ∈ half) :
    (∑ j, edge s i j) = (∑ j, if nb i j ∈ half then edge s i j else 0) +
      (if i 0 = 0 then planeEdge s i else 0) := by
  have x := (Finset.mem_filter.mp m).2
  have q (j : C19Neighbor) : (nb i j) 0 = i 0 + c19Coord 0 j := rfl
  have n : ∀ j : C19Neighbor, -1 ≤ c19Coord 0 j := by decide
  have w (j) (r : nb i j ∉ half) (g : 0 ≤ (nb i j) 0) : edge s i j = 0 := by
    simp [edge,outflux,area,probe,hi _ g r]
  split
  · rename_i z
    rw [planeEdge,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have nj := n j
    have qj := q j
    by_cases t : nb i j ∈ half
    · have a := (Finset.mem_filter.mp t).2
      simp [t,show c19Coord 0 j ≠ -1 by omega]
    · by_cases u : c19Coord 0 j = -1
      · simp [t,u]
      · simp [t,u,w j t (by omega)]
  · rename_i z
    rw [add_zero]
    apply Finset.sum_congr rfl
    intro j _
    have nj := n j
    symm
    rw [ite_eq_left_iff]
    intro t
    exact (w j t (by rw [q];omega)).symm

theorem transverse (s : Duo) (hs : confines s) :
    (∑ i ∈ half, if i 0 = 0 then planeEdge s i else 0) = cutFlow s := by
  rw [finite_cut s hs,← Finset.sum_filter,← Finset.sum_product']
  symm
  apply Finset.sum_bij' (fun e _ => pt e.1 e.2) (fun i _ => (i 1, i 2))
  · rintro ⟨y,z⟩ m
    simp only [Finset.mem_product,block,Finset.mem_Icc] at m
    simp only [Finset.mem_filter,half,mem_box,Late.inside]
    refine ⟨⟨?_,by simp [pt]⟩,by simp [pt]⟩
    intro j;fin_cases j <;> simp [pt,abs_le] <;> omega
  · intro i m
    have a := (mem_box 1 i).mp (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
    have b := a 1
    have c := a 2
    simp only [abs_le] at b c
    simp only [Finset.mem_product,block,Finset.mem_Icc]
    omega
  · rintro ⟨y,z⟩ _
    rfl
  · intro i m
    have a := (Finset.mem_filter.mp m).2
    funext j;fin_cases j <;> simp [pt,a]
  · intro _ _;rfl

/-- The complete signed cut equals the actual change of two-layer probe
charge on the inner side. Internal bonds cancel with their reverses. -/
theorem gain (x y : Duo) (q : confines y) (a : held y) :
    amount y (tick x y) - amount x y = cutFlow y := by
  have b (i : Site) : count y (tick x y) i - count x y i = ∑ j, edge y i j := by
    rw [← neg_sub,tracer_balance,← Finset.sum_neg_distrib];rfl
  have add : (∑ i ∈ half, ∑ j, if nb i j ∈ half then edge y i j else 0) +
      (∑ i ∈ half, if i 0 = 0 then planeEdge y i else 0) = cutFlow y := by
    rw [internal_zero,zero_add,transverse y q]
  rw [amount,amount,← Finset.sum_sub_distrib,← add,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i m => (b i).trans (across y a i m)

end Dent.WakeTest
