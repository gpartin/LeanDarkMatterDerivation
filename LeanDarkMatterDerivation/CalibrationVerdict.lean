/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.TimeRecord

import LeanDarkMatterDerivation.Ambiguity

noncomputable section
namespace Dent.WakeTest.Scale
open Dent.Ring.Return
open Dent.Sheets hiding field
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G
open Dent.WakeTest.Memory Dent.WakeTest.Budget
open Inference.Region (ball)
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

/-- The only layer with an apparent surplus in the live rest-mode
conversion must have a direct local carrier term in the probe equation. -/
def contact (n : ℕ) :=
  (wt ((field true n).p O):ℂ) * (field true n).u O

theorem coupled_at_peak : contact 3 ≠ 0 := by
  have h := overlap.2
  intro t
  rcases mul_eq_zero.mp t with e|e
  · have z : wt ((field true 3).p O) = 0 := by exact_mod_cast e
    rw [z,zero_mul] at h
    exact (lt_irrefl _ h)
  · rw [e,show wt 0 = 0 by simp [wt],mul_zero] at h
    exact (lt_irrefl _ h)

theorem direct_term :
    right (field true 3) O ≠ ap (probe (field true 3)) O := by
  intro eq
  apply coupled_at_peak
  let a := ap (probe (field true 3)) O
  change a - contact 3 = a at eq
  have h := sub_eq_iff_eq_add.mp eq
  exact add_left_cancel (show a + contact 3 = a + 0 by rw [← h,add_zero])

attribute [local irreducible] field response expense inferred measuredEnergy spatial contact

theorem material_peak (n : ℕ) (l : 2 ≤ n) (u : n ≤ 4) :
    measuredEnergy n < inferred (data true) (data false) (n-1) ↔ n = 3 := by
  rw [audit_energy,measured,Nat.sub_add_cancel (by omega)]
  exact one_reading n l u

theorem no_joint_reading :
    ¬ ∃ n, 2 ≤ n ∧ n ≤ 4 ∧ contact n = 0 ∧
      (measuredEnergy n < spatial n ∨
        measuredEnergy n < inferred (data true) (data false) (n-1)) := by
  rintro ⟨n,l,u,clear,hs|hd⟩
  · obtain ⟨_,p,_,r⟩ := comparison n l u
    rw [audit_energy] at hs
    linarith only [p,r,hs]
  · have z := (material_peak n l u).mp hd
    exact coupled_at_peak (z ▸ clear)

theorem no_sustained_excess :
    ¬ ∃ n, 2 ≤ n ∧ n+1 ≤ 4 ∧
      measuredEnergy n < inferred (data true) (data false) (n-1) ∧
      measuredEnergy (n+1) < inferred (data true) (data false) n := by
  rintro ⟨n,l,u,a,b⟩
  have c := (material_peak n l (by omega)).mp a
  have d := (material_peak (n+1) (by omega) u).mp (by simpa using b)
  omega

/-- Finite verdict. Inward net transfer compared with a probe alone is
compatible with the failure of the isolated-excess test. -/
theorem verdict :
    (∀ s, Stage1.FreelyEvolves h (fun n => fields (field s n))) ∧
    (∀ n, 2 ≤ n → n ≤ 4 → 0 < spatial n ∧ 6*spatial n < measuredEnergy n) ∧
    (∀ n, 2 ≤ n → n ≤ 4 →
      (measuredEnergy n < inferred (data true) (data false) (n-1) ↔ n = 3)) ∧
    contact 3 ≠ 0 ∧ cutFlow (field true 2) < 0 ∧ 0 < cutFlow (field true 3) ∧
    0 < actual true true - actual false true := by
  refine ⟨stage_three.1,?_,material_peak,coupled_at_peak,motion⟩
  intro n l u
  rw [audit_energy]
  obtain ⟨_,b,_,d⟩ := comparison n l u
  exact ⟨b,d⟩

end Dent.WakeTest.Scale
