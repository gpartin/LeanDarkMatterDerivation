/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.WakeCut
import LeanDarkMatterDerivation.WakeInput

noncomputable section
namespace Dent.WakeTest
open Dent.Ring.Return
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


def clearOf (i : Site) := i ≠ O ∧ i ≠ W

theorem away (y z : ℤ) (h : y ∉ block ∨ z ∉ block) :
    clearOf (pt y z) ∧ ∀ j, clearOf (nb (pt y z) j) := by
  simp only [block,Finset.mem_Icc] at h
  have r (i : Site) (a : i = O ∨ i = W) : i 1 = 0 ∧ i 2 = 0 := by
    rcases a with e|e <;> rw [e] <;> exact ⟨rfl,rfl⟩
  have q (i : Site) (u v : ℤ) (a : i 1 = y+u) (b : i 2 = z+v)
      (c : -1 ≤ u ∧ u ≤ 1) (d : -1 ≤ v ∧ v ≤ 1) : clearOf i := by
    rw [clearOf,← not_or]
    intro f
    have := r i f
    omega
  refine ⟨q _ 0 0 (by simp [pt]) (by simp [pt]) (by decide) (by decide),?_⟩
  have d : ∀ k : Fin 3, ∀ j : C19Neighbor, -1 ≤ c19Coord k j ∧ c19Coord k j ≤ 1 := by decide
  intro j
  exact q _ _ _ rfl rfl (d 1 j) (d 2 j)

theorem quiet (s l k : Bool) (i : Site) (a : clearOf i) :
    (prior s).u i = 0 ∧ (sample s l k).u i = 0 := by
  simp [prior,sample,oldU,sense,pad,a.1,a.2]

theorem small (s l k : Bool) : confines (sample s l k) := by
  intro y z d
  exact (quiet s l k _ (away y z d).1).2

theorem small_next (s l k : Bool) : confines (next s l k) := by
  intro y z d
  obtain ⟨a,b⟩ := away y z d
  obtain ⟨r,t⟩ := quiet s l k _ a
  exact Ring.Plane.node_zero _ _ _ r t fun j => (quiet s l k _ (b j)).2

end Dent.WakeTest
