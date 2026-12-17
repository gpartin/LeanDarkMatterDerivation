/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.PlaneData

noncomputable section
namespace Dent.Ring.Plane
open Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


def wide (n : ℕ) (i : Site) := ∃ k : Fin 3, k ≠ 2 ∧ (i k < -(n:ℤ) ∨ (n:ℤ) < i k)

theorem weak {i n m} (a : wide n i) (b : m ≤ n) : wide m i := by
  obtain ⟨k,r,h⟩ := a
  exact ⟨k,r,by omega⟩

theorem spread_bound {i n} (a : wide (n+1) i) (j : C19Neighbor) : wide n (nb i j) := by
  obtain ⟨k,r,h⟩ := a
  have d : ∀ k : Fin 3, ∀ j : C19Neighbor, -1 ≤ c19Coord k j ∧ c19Coord k j ≤ 1 := by decide
  refine ⟨k,r,?_⟩
  change i k + c19Coord k j < _ ∨ _ < i k + c19Coord k j
  have := d k j
  omega

theorem sensor_zero {i} (a : wide 0 i) : sensor i = 0 := by
  have z (j : ℤ) : i ≠ axis j := by
    obtain ⟨k,r,h⟩ := a
    rintro rfl
    fin_cases k <;> simp_all [axis]
  simp [sensor,atSite,near,far,z]

theorem node_zero (s t : Duo) (i : Site) (o : s.u i = 0) (p : t.u i = 0)
    (q : ∀ j, t.u (nb i j) = 0) : (tick s t).u i = 0 := by
  have l : lap (area (probe t)) i = 0 := by
    rw [mean_lap]
    simp [area,probe,p,q]
  simp only [tick,right,ap,l]
  simp [probe,p,o]

/-- A two-layer light cone for the probe component, independent of the
source and of the size or spatial variation of the live substrate. -/
theorem support_u (b : ℂ) (n : ℕ) :
    ∀ i, wide (n-1) i → (runRing 1 b n).u i = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => intro i h; simp [runRing,history,first,sensor_zero h]
  | one => intro i h; exact sensor_zero h
  | more n l r =>
    intro i h
    exact node_zero (runRing 1 b n) (runRing 1 b (n+1)) i
      (l i (weak h (by omega))) (r i (weak h (by omega)))
      (fun j => r _ (spread_bound h j))

def point (x y : ℤ) : Site := ![x,y,1]
def transfer (b : ℂ) (n : ℕ) (x y : ℤ) : ℝ :=
  ∑ j : C19Neighbor, if c19Coord 2 j = 1 then
    -outflux h (probe (runRing 1 b n)) (point x y) j else 0
def plane (b : ℂ) (n : ℕ) := ∑' x : ℤ, ∑' y : ℤ, transfer b n x y

theorem zero_out (b : ℂ) {n : ℕ} (hn : n ≤ 4) (x y : ℤ)
    (z : x ∉ Finset.Icc (-3) 3 ∨ y ∉ Finset.Icc (-3) 3) : transfer b n x y = 0 := by
  have w : wide 3 (point x y) := by
    simp only [Finset.mem_Icc] at z
    rcases z with z | z
    · exact ⟨0, by decide, by simp [point]; omega⟩
    · exact ⟨1, by decide, by simp [point]; omega⟩
  have p := support_u b n _ (weak w (by omega))
  simp [transfer,outflux,probe,area,p]

theorem finite_plane (b : ℂ) {n : ℕ} (hn : n ≤ 4) :
    plane b n = ∑ x ∈ Finset.Icc (-3:ℤ) 3, ∑ y ∈ Finset.Icc (-3:ℤ) 3, transfer b n x y := by
  rw [plane,tsum_eq_sum (s := Finset.Icc (-3:ℤ) 3)]
  · apply Finset.sum_congr rfl
    intro x _
    exact tsum_eq_sum fun y g => zero_out b hn x y (.inr g)
  · intro x g
    simp only [zero_out b hn x _ (.inl g),tsum_zero]

theorem crossing : ∀ j : C19Neighbor, c19Coord 2 j = 1 ↔
    j = 4 ∨ j = 11 ∨ j = 13 ∨ j = 15 ∨ j = 17 := by decide

end Dent.Ring.Plane
