/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReturnShare

noncomputable section
namespace Dent.WakeTest.Memory
open Dent.Ring.Return Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G


open Dent.Inference.Region (ball)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def exterior (i : Site) := i ∈ ball ∨ box e (C3n false i) (C3n true i) (-10) 10
instance (i : Site) : Decidable (exterior i) := by unfold exterior;infer_instance
theorem outside : ∀ j k, exterior (nb (nb O j) k) := by decide +kernel

end Dent.WakeTest.Memory
