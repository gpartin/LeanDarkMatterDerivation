/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RecoveryResult

noncomputable section
namespace Dent.Recovery
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Dent.Late (inside inc outer)

open Dent.Compact (EqualAt tick_eq)

/-- Outside the prepared core both transverse Ψ components and complex χ
can have arbitrary initial data. No influence from them is suppressed. -/
def agree (r : ℕ) (d : ℝ) (v : Duo) :=
  ∀ i, inside r i → EqualAt v (embedDent (initial r d)) i

theorem domain {r d x y} (a : agree r d x) (b : agree r d y) (n : ℕ) :
    ∀ {j i}, j+n ≤ r+1 → j ≤ r → inside j i →
      EqualAt (history x y n) (state r d n) i := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun _ k hi => a _ (inc hi k)
  | one => exact fun _ k hi => b _ (inc hi k)
  | more n prev curr =>
    intro j i k w hi
    have z : state r d (n+2) = tick (state r d n) (state r d (n+1)) := by
      simp only [history_eq,history]
    rw [z,history]
    exact tick_eq (prev (by omega) w hi) (curr (by omega) w hi)
      (fun t => curr (by omega) (by omega) (outer hi t))

theorem unaffected {r d x y} (a : agree r d x) (b : agree r d y)
    (j : ℕ) (k : j ≤ r) :
    clock (history x y (j+1)) O = clock (state r d (j+1)) O := by
  have t := (domain a b (j+1) (by omega) (by omega) (origin 0)).2.2
  change Real.sqrt (density (cz ((history x y (j+1)).c O))) / 19 =
    Real.sqrt (density (cz ((state r d (j+1)).c O))) / 19
  rw [t]

theorem external_half {d : ℝ} (p : 0 < d) (q : d < 19) :
    ∃ n, ∀ r ≥ n, ∀ x y, agree r d x → agree r d y →
      Stage1.FreelyEvolves h (fun j => fields (history x y j)) ∧
      first (fun j => (19-d/2)/19 ≤ clock (history x y (j+1)) O) n := by
  obtain ⟨n,t,_⟩ := ceiling p q
  refine ⟨n,?_⟩
  intro r w x y a b
  have h := t r w
  refine ⟨coupled_free _ _,?_,?_⟩
  · dsimp only
    rw [unaffected a b n w];exact h.1
  · intro j z
    dsimp only
    rw [unaffected a b j (by omega)]
    exact h.2 j z

end Dent.Recovery
