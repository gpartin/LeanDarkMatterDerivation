/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.WakeCoeff
import LeanDarkMatterDerivation.PlaneData

noncomputable section
namespace Dent.WakeTest
open Dent.Ring.Return
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


def atCut (g : Site → G) (y z : ℤ) :=
  let a := Ring.Plane.pair g ![0,y,z]
  2*a 1 + a 6 + a 7 + a 10 + a 11
def three (f : ℤ → ℤ) := f (-1)+f 0+f 1
def net (g : Site → G) := three fun y => three (atCut g y)
def earlyN (s l k : Bool) := net (areaN s l k)
def laterN (s l k : Bool) := net (advanced s l k)

def factorD (x : ℤ) := 361^2*x^4
def between (r n a b : ℤ) : Prop := a*factorD r < n*10^9 ∧ n*10^9 < b*factorD r
instance (r n a b : ℤ) : Decidable (between r n a b) := by unfold between;infer_instance

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

theorem blank (l : Bool) :
    earlyN false l false = 0 ∧ laterN false l false = 0 := by
  cases l <;> decide +kernel

theorem residual :
    between d (earlyN true false false) 340 341 ∧
    between e (laterN true false false) 80597 80598 := by decide +kernel

theorem matched :
    between d (earlyN true true false) 339 340 ∧
    between e (laterN true true false) 79446 79447 := by decide +kernel

theorem identical :
    between d (earlyN true true true) (-30068) (-30067) ∧
    between e (laterN true true true) 55327 55328 := by decide +kernel

end Dent.WakeTest
