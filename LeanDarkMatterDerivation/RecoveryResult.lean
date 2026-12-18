/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RecoveryWide

import LeanDarkMatterDerivation.RecoveryFront
import LeanDarkMatterDerivation.RecoveryRate

noncomputable section
namespace Dent.Recovery
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Dent.Late (inside inc outer)

theorem unique {r : ℕ} {d : ℝ} {m n : ℕ} (a : half r d m) (b : half r d n) : m = n :=
  le_antisymm (le_of_not_gt fun h => a.2 n h b.1) (le_of_not_gt fun h => b.2 m h a.1)

/-- Width can strictly delay half recovery. For fixed positive depth
the half-time is eventually constant, even though the first edge
influence reaches the center strictly later for every larger radius. -/
theorem verdict {d : ℝ} (p : 0 < d) (q : d ≤ 1) :
    (∀ r, Stage1.FreelyEvolves h (fun n => fields (state r d n))) ∧
    half 0 d 3 ∧
    (∀ r ≥ 1, ∀ j ≤ 3, ¬ reached r d j) ∧
    (∀ r, depth r d (r+2) O < depth (r+1) d (r+2) O) ∧
    ∃ n, 3 < n ∧ 1300 ≤ sizeTime d n ∧
      (∀ j < n, sizeTime d j < 60000) ∧
      (∀ r j, j ≤ r → j < n → ¬ reached r d j) ∧
      ∀ r ≥ n, half r d n := by
  have t : d < 19 := by linarith
  obtain ⟨n,a⟩ := onset p t
  have last := saturation p t a
  have bigger : 3 < n := by
    by_contra! z
    exact early 3 (by decide) p q n z (last 3 z).1
  exact ⟨fun r => free r d,single p q,fun r w => early r w p q,
    fun r => (sharp r p).2,n,bigger,(band p q a).1,(band p q a).2,
    fun _ _ => interior_before p t a,last⟩

/-- Refutes strict increase at every size for the full depth range. -/
theorem equal_neighbors {d : ℝ} (p : 0 < d) (q : d < 19) :
    ∃ n, ∀ r ≥ n, half r d n ∧ half (r+1) d n := by
  obtain ⟨n,k,_⟩ := ceiling p q
  exact ⟨n,fun r w => ⟨k r w,k (r+1) (by omega)⟩⟩

end Dent.Recovery
