/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.LiveScale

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

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 35000000

def bounded (m : ℤ) (x : Bool → Frame) (a b : ℤ) :=
  a*(361*m^4) < delta x ∧ delta x < b*(361*m^4)
instance (m x a b) : Decidable (bounded m x a b) := by unfold bounded; infer_instance

theorem low2 : bounded d two (-10) 10 := by decide +kernel
theorem high3 : bounded e threeF 700 900 := by decide +kernel
theorem low4 : bounded f four 400 730 := by decide +kernel

theorem read_bound {a b : ℤ} {m n X} (p : 0 < m)
    (r : ∀ s, Represents m (X s) (field s n)) (k : bounded m X a b) :
    (a:ℝ) < response n ∧ response n < (b:ℝ) := by
  have t : (a:ℝ)*(361*(m:ℝ)^4) < (delta X:ℝ) ∧
      (delta X:ℝ) < (b:ℝ)*(361*(m:ℝ)^4) := by unfold bounded at k;exact_mod_cast k
  have pos : 0 < 361*(m:ℝ)^4 := by positivity
  rw [difference_eq r,mul_comm (361*(m:ℝ)^4)] at t
  exact ⟨(mul_lt_mul_iff_left₀ pos).mp t.1,(mul_lt_mul_iff_left₀ pos).mp t.2⟩

end Dent.WakeTest.Scale
