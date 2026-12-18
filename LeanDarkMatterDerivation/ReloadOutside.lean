/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadBounds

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
set_option maxHeartbeats 18000000
set_option Elab.async false

/-- The amplitude bounds on exterior sites are integral multiples of 1/10000. -/
def outsideN (n : ℕ) (x y : ℤ) (o : Bool) (l u : ℤ) :=
  l*(base (n+1))^2 ≤ 10000*delta n x o ∧
  10000*delta n y o ≤ u*(base (n+1))^2 ∧ sideN n y o (-9) 9
instance (n x y o l u) : Decidable (outsideN n x y o l u) := by unfold outsideN;infer_instance

def farN (n : ℕ) (x y : ℤ) :=
  outsideN n x y false 200 100 ∧ outsideN n x y true 200 100
instance (n x y) : Decidable (farN n x y) := by unfold farN;infer_instance
theorem outer1 : farN 1 1 2 ∧ farN 1 (-2) (-3) := by decide +kernel
theorem outer2 : farN 2 1 2 ∧ farN 2 (-2) (-3) := by decide +kernel
theorem outer3 : farN 3 1 2 ∧ farN 3 (-2) (-3) := by decide +kernel

def loadN (x : ℤ) :=
  let g := point true 1
  361*(areaN x).mag + 2*((areaN x).bar.mul (Rows.axial 0 (mixed g.a g.p) x)).x

theorem pressed : 0 < loadN 0 ∧ 0 < loadN (-1) := by decide +kernel

end Dent.Reload
