/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowEncode

noncomputable section
namespace Dent.Rows
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (Pattern standing travel EqualAt clip tick_eq record inward bond_same)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

open Dent.Ring.Return G

def atN (s : Bool) (k : ℤ) (n : ℕ) := (coeff s k n).2
def mark (s : Bool) (k : ℤ) (n : ℕ) (x : ℤ) :=
  let y := atN s k n
  (y.b x).mul (y.u x)
def signed (s : Bool) (k : ℤ) (n : ℕ) :=
  -(((mark s k n 2).bar.mul (mark s k n 1)).y)
def depth (s : Bool) (k : ℤ) (n : ℕ) := ((atN s k n).b 1).mag

set_option maxRecDepth 32000
set_option maxHeartbeats 15000000
set_option Elab.async false

/-- Index n denotes layer n+1. -/
theorem signal :
    ((atN true 0 1).a 0).mag < ((atN false 0 1).a 0).mag ∧
    depth true 0 1 = depth false 0 1 ∧
    depth true 0 2 < depth true 2 2 ∧ depth true 2 2 < depth false 0 2 ∧
    0 < (((atN true 0 1).a 0).mul ((atN true 0 1).p 0)).mag := by decide +kernel

theorem start_zero :
    signed true 0 0 = 0 ∧ signed true 0 1 = 0 ∧ signed true 2 0 = 0 ∧ signed true 2 1 = 0 := by decide +kernel

theorem step_three :
    0 < signed true 2 2 ∧ signed true 2 2 < signed true 0 2 ∧
    signed false 0 2 = 0 := by decide +kernel

theorem step_four :
    0 < signed true 2 3 ∧ signed true 2 3 < signed true 0 3 ∧
    signed false 0 3 = 0 := by decide +kernel

theorem step_five :
    0 < signed true 2 4 ∧ signed true 2 4 < signed true 0 4 ∧
    signed false 0 4 = 0 := by decide +kernel

/-- Bracket relative to the stationary, uniform-in-z control. -/
def margin (n : ℕ) :=
  101*signed true 2 n < 100*signed true 0 n ∧ 100*signed true 0 n < 103*signed true 2 n

instance (n : ℕ) : Decidable (margin n) := by unfold margin;infer_instance
theorem margins : margin 2 ∧ margin 3 ∧ margin 4 := by decide +kernel

end Dent.Rows
