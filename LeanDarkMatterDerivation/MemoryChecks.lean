/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReturnShare

noncomputable section
namespace Dent.WakeTest.Memory
open Dent.Ring.Return Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G


set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem early :
    box d (C false O) (C true O) 580 610 ∧
    box d (C false R) (C true R) 580 610 ∧
    box e (C3n false O) (C3n true O) 1050 1200 ∧
    box e (C3n false R) (C3n true R) 1050 1200 := by decide +kernel

theorem post :
    box f (whole false) (whole true) 1900 2300 := by decide +kernel

theorem stripped :
    box f (kept false) (kept true) 1250 1800 := by decide +kernel

theorem inner :
    ∀ j : C19Neighbor, j ≠ 0 →
      box e (C3n false (nb O j)) (C3n true (nb O j)) (-1) 20 := by decide +kernel

end Dent.WakeTest.Memory
