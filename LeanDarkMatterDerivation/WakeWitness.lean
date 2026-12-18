/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.WakeResult

noncomputable section
namespace Dent.WakeTest
open Dent.Ring.Return
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


/-- In the release-matched comparison all direct carrier terms on the
two planes vanish. Even the older χ and probe data coincide. -/
theorem isolation (l : Bool) :
    (prior true).c = (prior false).c ∧ (prior true).u = (prior false).u ∧
    (sample true l false).u = (sample false l false).u ∧
    (∀ i : Site, i 0 ≤ 0 → (sample true l false).p i = 0 ∧
      (sample false l false).p i = 0) ∧
    wt ((sample true l false).c O) < wt ((sample true l false).c W) :=
  ⟨rfl,rfl,rfl,fun i v => ⟨zeroP _ _ _ i v,zeroP _ _ _ i v⟩,(dented l).2.1⟩

def actual (s same : Bool) := amount (runProbe s same 3) (runProbe s same 4)

theorem link (s same : Bool) : actual s same = reading s true (s && same) := by
  have a := free_launch s same
  have b : runProbe s same 4 = tick (runProbe s same 2) (runProbe s same 3) := rfl
  rw [actual,b,a.2.2.2,a.2.2.1];rfl

theorem history_departure (same : Bool) (i : Site) :
    charge (row (runProbe true same 0)) (row (runProbe true same 1)) i =
      (if i = O then 4/361 else 0) ∧
    charge (row (runProbe true same 1)) (row (runProbe true same 2)) i =
      (if i = R then 4/361 else 0) ∧
    (i 0 ≤ 0 → (runProbe true same 2).p i = 0) := by
  rw [(free_launch true same).2.2.1,Bool.true_and]
  exact ⟨(departure same i).1,(departure same i).2,zeroP _ _ _ i⟩

attribute [local irreducible] totalDrive next reading

theorem release_pair (l : Bool) :
    Stage1.FreelyEvolves h (fun n => fields (history (prior true) (sample true l false) n)) ∧
    0 < totalDrive (next true l false) ∧
    1 < reading true l false := by
  refine ⟨coupled_free _ _,phase_test l false (by simp),?_⟩
  cases l
  · linarith only [generated.1,(control false).2.2]
  · linarith only [at_release.1,(control true).2.2]

attribute [local irreducible] actual amount runProbe

theorem witness :
    (∀ s same, Stage1.FreelyEvolves h (fun n => fields (runProbe s same n))) ∧
    (∀ s same i, (runProbe s same 0).c i = 19 ∧ (runProbe s same 1).c i = 19) ∧
    (initial true true).u = (initial false true).u ∧
    (prior true).u = (prior false).u ∧
    (∀ same, amount (runProbe true same 1) (runProbe true same 2) = 1) ∧
    (∀ same, actual false same = 1) ∧
    25259/10^9 < actual true true - actual false true ∧
    actual true true - actual false true < 25261/10^9 ∧
    79785/10^9 < actual true false - actual false false ∧
    actual true false - actual false false < 79787/10^9 := by
  refine ⟨fun s m => (free_launch s m).1,fun s m => (free_launch s m).2.1,
    same_probe.1,same_probe.2,?_,?_,?_,?_,?_⟩
  · intro m
    rw [(free_launch true m).2.2.1]
    unfold runProbe
    exact one_inside true true _
  · intro m; rw [link];exact (control true).2.2
  · rw [link,link]; exact same_start.2.2.1
  · rw [link,link]; exact same_start.2.2.2
  · rw [link,link]; exact at_release

end Dent.WakeTest
