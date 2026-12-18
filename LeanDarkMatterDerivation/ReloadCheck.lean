/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadEncode

noncomputable section
namespace Dent.Reload
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (EqualAt clip tick_eq inward)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.Ring.Return G

set_option maxRecDepth 35000
set_option maxHeartbeats 20000000
set_option Elab.async false

def sideN (n : ℕ) (x : ℤ) (o : Bool) (l u : ℤ) : Prop :=
  let v := fun s => if o then (point s n).b x else (point s n).a x
  let m := (base (n+1))^2
  324*m ≤ (v true).mag ∧ (v true).mag ≤ 400*m ∧
  324*m ≤ (v false).mag ∧ (v false).mag ≤ 400*m ∧
  l*m ≤ 10*delta n x o ∧ 10*delta n x o ≤ u*m
instance (n x o l u) : Decidable (sideN n x o l u) := by unfold sideN;infer_instance

def bothN (n : ℕ) (x y : ℤ) (l u : ℤ) :=
  sideN n x false l u ∧ sideN n x true 0 30 ∧
  sideN n y false (-9) 9 ∧ sideN n y true (-9) 9
instance (n x y l u) : Decidable (bothN n x y l u) := by unfold bothN;infer_instance

theorem edge0 : bothN 0 0 1 21 25 ∧ bothN 0 (-1) (-2) 21 25 := by decide +kernel
theorem edge1 : bothN 1 0 1 38 50 ∧ bothN 1 (-1) (-2) 38 50 := by decide +kernel
theorem edge2 : bothN 2 0 1 51 100 ∧ bothN 2 (-1) (-2) 51 100 := by decide +kernel
theorem edge3 : bothN 3 0 1 51 200 ∧ bothN 3 (-1) (-2) 51 200 := by decide +kernel

theorem firstPair : readN true 0 = 0 ∧ readN false 0 = 0 ∧
    readN false 1 = 0 := by decide +kernel
theorem afterOne : readN false 2 = 0 ∧ 0 < readN true 2 := by decide +kernel
theorem afterTwo : readN false 3 < readN true 3 ∧ 0 < readN true 3 := by decide +kernel
theorem secondRef : readN false 3 < 0 := by decide +kernel
theorem earlySign : readN true 1 < 0 := by decide +kernel
theorem netSign : readN true 1 * (linear (base 2))^4 + readN true 2 > 0 := by decide +kernel

theorem powerN :
    7*(base 3)^2 ≤ 10*((point true 2).p 0).mag ∧
    7*(base 3)^2 ≤ 10*((point true 2).p (-1)).mag := by decide +kernel

def areaN (x : ℤ) := ((point true 1).a x).mul ((point true 1).p x)
theorem flows : ((areaN (-1)).bar.mul (areaN 0)).y < 0 := by decide +kernel

end Dent.Reload
