/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReturnShare

noncomputable section
namespace Dent.WakeTest.Memory
open Dent.Ring.Return Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G


open Inference.Region (ball member)
open Late (inside outer inc)

/-- Both the source and the matching probes have compact initial data. -/
theorem finite_launch (s : Bool) (i : Site) (hi : ¬inside 2 i) :
    (field s 0).p i = 0 ∧ (field s 1).p i = 0 ∧
    (field s 0).u i = 0 ∧ (field s 1).u i = 0 := by
  have b (x : Site) (q : ¬inside 1 x) : pad x = 0 := by
    have o : x ≠ O := fun e => q (e.symm ▸ (by decide : inside 1 O))
    have w : x ≠ W := fun e => q (e.symm ▸ (by decide : inside 1 W))
    simp [pad,o,w]
  have small : ¬inside 1 i := fun r => hi (inc r (by decide))
  have no : i ∉ insert O shell := by
    intro u
    rcases Finset.mem_insert.mp u with k|k
    · subst i;exact small (by decide)
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp k
    exact small (e ▸ outer (show inside 0 O by decide) j)
  have a (j) : pad (nb i j) = 0 := by
    apply b;intro u
    have k := outer u (c19Reverse j)
    rw [show nb (nb i j) (c19Reverse j) = i from infiniteGeometry.neighbor_reverse i j] at k
    exact hi k
  have z := compact_launch 0 i no
  change (launch 0).p i = 0 ∧ wave i = 0 at z
  change (initial s true).p i = 0 ∧ (prior s).p i = 0 ∧
    (initial s true).u i = 0 ∧ (prior s).u i = 0
  cases s <;> simp [initial,prior,ap,probe,mean_lap,area,oldU,a,b i small,z.1,z.2]

def crossingFlow (n : ℕ) :=
  ∑ i ∈ ball, ∑ j : C19Neighbor, if nb i j ∈ ball then 0
    else outflux h (row (field true n)) i j

set_option maxRecDepth 10000 in
theorem outward_sign : ∀ j, nb R j ∈ ball ∨
    0 < ((A true (nb R j)).bar.mul (A true R)).y := by decide +kernel

attribute [local irreducible] field A d

set_option maxHeartbeats 1800000 in
theorem passing (j) (g : nb R j ∉ ball) :
    0 < outflux h (row (field true 2)) R j := by
  have a (i) : (A true i).val = (d:ℂ)^2*area (row (Y true)) i := by
    rw [← Int.cast_pow];unfold A;exact area_enc (c2 true) (p2 true) i
  have t : (0:ℝ) < (((A true (nb R j)).bar.mul (A true R)).val).im := by
    change (0:ℝ) < (((A true (nb R j)).bar.mul (A true R)).y:ℝ)
    exact_mod_cast (outward_sign j).resolve_left g
  rw [times,barred,a,a,imag_scaled] at t
  have p : (0:ℝ) < d := by exact_mod_cast dp
  have v := (mul_pos_iff_of_pos_left (pow_pos p 4)).mp t
  rw [second,outflux]
  exact mul_pos (mul_pos (by unfold h;norm_num) (by unfold c19Weight;split <;> norm_num)) v

theorem net_out : 0 < crossingFlow 2 := by
  unfold crossingFlow
  rw [Finset.sum_eq_single_of_mem R (member 0)]
  · apply Finset.sum_pos'
    · intro j _
      split
      · exact le_rfl
      · exact (passing j (by assumption)).le
    · exact ⟨0,Finset.mem_univ _,by simp only [activity.2.1,ite_false];exact passing 0 activity.2.1⟩
  intro i gi ni
  have z : (field true 2).p i = 0 := by
    rw [second]
    change (released 0).p i = 0
    rcases Finset.mem_insert.mp gi with o|m
    · rw [o,source_empty]
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp m
    rw [← e]
    exact (release_other 0 j (fun t => ni (by rw [← e,t];rfl))).1
  simp [outflux,area,row,z]

end Dent.WakeTest.Memory
