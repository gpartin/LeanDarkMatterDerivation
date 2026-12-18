/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.MemoryRegion

import LeanDarkMatterDerivation.MemoryFlow

noncomputable section
namespace Dent.WakeTest.Memory
open Dent.Ring.Return Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G


open Inference.Region (ball enclosed)

set_option maxHeartbeats 2000000 in
theorem matched_history :
    (field true 0).u = (field false 0).u ∧ (field true 1).u = (field false 1).u := by
  simp only [field,runProbe,history]
  exact same_probe

attribute [local irreducible] runProbe outflux crossingFlow report charge gap saved
  Dent.load enclosed carrier

set_option maxHeartbeats 1500000 in
/-- Finite collective memory with a live, returning carrier. All readings
refer to the same compact launch with a matched probe-only reference.
These signs do not compare the estimate against the local energy. -/
theorem stage_three :
    (∀ s, Stage1.FreelyEvolves h (fun n => fields (field s n))) ∧
    (∀ s i, (field s 0).c i = 19 ∧ (field s 1).c i = 19) ∧
    (∀ s i, ¬Late.inside 2 i →
      (field s 0).p i = 0 ∧ (field s 1).p i = 0 ∧
      (field s 0).u i = 0 ∧ (field s 1).u i = 0) ∧
    (field true 0).u = (field false 0).u ∧
    (field true 1).u = (field false 1).u ∧
    outflux h (row (field true 1)) O 0 = 4/361 ∧
    0 < crossingFlow 2 ∧ 0 < outflux h (row (field true 3)) O 0 ∧
    (field true 2).p O = 0 ∧
    9997/10000 < wt ((field true 3).p O) ∧
    360 < Dent.load (row (field true 2)) (row (field true 3)) O ∧
    carrier (field true 2) O = 0 ∧
    0 < gap 2 O ∧ gap 2 O < gap 3 O ∧ gap 3 O < saved ∧ saved < gap 4 O ∧
    0 < report 2 ∧ report 2 < report 3 ∧
    0 < enclosed ball memory ∧ 0 < enclosed ball refill ∧
    report 4 = enclosed ball memory + enclosed ball refill ∧ 0 < report 4 := by
  obtain ⟨a,b,c,d',_⟩ := survives
  obtain ⟨x,y,z⟩ := separate
  exact ⟨fun s => (free_launch s true).1,fun s => (free_launch s true).2.1,
    finite_launch,matched_history.1,matched_history.2,activity.1,net_out,renewed,
    return_load.1,return_load.2.1,return_load.2.2.1,no_current_load true,
    a,b,c,d',regional.1,regional.2,x,y,z,lt_of_lt_of_eq (add_pos x y) z.symm⟩

end Dent.WakeTest.Memory
