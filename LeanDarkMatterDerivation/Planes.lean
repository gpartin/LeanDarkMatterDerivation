/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Return

noncomputable section
namespace Dent.Late
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter

/-- Finite patch of a four-plane profile. All interior +x and -x shells have
weight six each in the full C19 sum. Layers 1 and 3 have the same value. -/
abbrev Triple := Fin 3 → ℂ
def band (k : ℤ) : Fin 3 := if k%4 = 0 then 0 else if k%4 = 2 then 2 else 1
def plane (i : Site) := band (i 0)
def L (f : Triple) : Triple :=
  ![12*(f 0 - f 1), 6*(2*f 1-f 0-f 2),12*(f 2-f 1)]

theorem by_plane (f : ℤ → ℂ) (i : Site) :
    lap (fun j => f (j 0)) i = 6*(2*f (i 0)-f (i 0-1)-f (i 0+1)) := by
  simp [lap,scalarC19Laplacian,infiniteGeometry,Fin.sum_univ_succ,c19Weight,c19Coord,
    sub_eq_add_neg]
  ring

theorem L_plane (f : Triple) (i : Site) :
    lap (fun j => f (plane j)) i = L f (plane i) := by
  unfold plane
  rw [by_plane (fun k => f (band k))]
  have cases : i 0 % 4 = 0 ∨ i 0 % 4 = 1 ∨ i 0 % 4 = 2 ∨ i 0 % 4 = 3 := by omega
  rcases cases with e|e|e|e <;>
    simp [band,L,Int.add_emod,Int.sub_emod,e] <;> ring

def inside (n : ℕ) (i : Site) := ∀ a, |i a| ≤ (n:ℤ)
instance (n : ℕ) (i : Site) : Decidable (inside n i) := by unfold inside; infer_instance

theorem inc {n m : ℕ} {i : Site} (hi : inside n i) (h : n ≤ m) : inside m i :=
  fun a => (hi a).trans (by omega)
theorem outer {n : ℕ} {i : Site} (hi : inside n i) (d : C19Neighbor) :
    inside (n+1) (nb i d) := by
  have offsets : ∀ a d, |c19Coord a d| ≤ 1 := by decide
  intro a
  change |i a + c19Coord a d| ≤ _
  exact (abs_add_le _ _).trans (by have := hi a; have := offsets a d; omega)

theorem local_lap {f : Field} {u : Triple} {n : ℕ} {i : Site}
    (hi : inside n i) (he : ∀ j, inside (n+1) j → f j = u (plane j)) :
    lap f i = L u (plane i) := by
  rw [← L_plane,mean_lap,mean_lap,he i (inc hi (by omega))]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by rw [he _ (outer hi d)]

theorem near_band {i : Site} (hi : plane i = 0) (d : C19Neighbor) :
    plane (nb i d) ≠ 2 := by
  have off : ∀ d, |c19Coord 0 d| ≤ 1 := by decide
  have hd := abs_le.mp (off d)
  have e : i 0 % 4 = 0 := by
    simp only [plane,band] at hi
    split at hi
    · assumption
    · split at hi <;> contradiction
  change band (i 0 + c19Coord 0 d) ≠ 2
  unfold band
  split
  · decide
  split
  · omega
  decide

end Dent.Late
