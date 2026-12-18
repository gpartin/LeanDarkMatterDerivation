/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CostFields

noncomputable section
namespace Dent.WakeTest.Budget
open Dent.Ring.Return
open Dent.Sheets hiding field
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G

open Dent.WakeTest.Memory
open Ring.Plane (share share_id)
open Inference.Region (ball enclosed gather)
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2


def dirs (g : C19Neighbor → ℤ) : ℤ := g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 +
  g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15 + g 16 + g 17
def weighted (g : C19Neighbor → ℤ) : ℤ :=
  dirs fun j => (if j.val < 6 then 2 else 1) * g j
def region (g : Site → ℤ) := g O + dirs fun j => g (nb O j)

set_option maxHeartbeats 1000000 in
theorem dirs_eq (g : C19Neighbor → ℤ) :
    (dirs g:ℝ) = ∑ j, (g j:ℝ) := by
  simp only [dirs,Fin.sum_univ_succ];push_cast
  ring

theorem weighted_eq (g : C19Neighbor → ℤ) :
    (weighted g:ℝ) = ∑ j, c19Weight j * (g j:ℝ) := by
  rw [weighted,dirs_eq]
  exact Finset.sum_congr rfl fun j _ => by unfold c19Weight;split <;> simp_all

theorem region_eq (g : Site → ℤ) :
    (region g:ℝ) = ∑ i ∈ ball, (g i:ℝ) := by
  rw [region,Int.cast_add,dirs_eq,gather]

def normalizer (m : ℤ) := 4*(denominator m)^2
def velocity (m : ℤ) (a b : G) := (b.sub (scale (linear m) a)).mag
def potential (m : ℤ) (p u c : G) :=
  let rho := p.mag + u.mag
  19^12 * m^10 * (c.mag - 361*m^2)^6 +
    19^20 * m^18 * (2*c.mag*rho + rho^2)
def linkN (m : ℤ) (x : Frame) (i k : Site) :=
  2 * 19^18 * m^18 * (((mixedP x i).sub (mixedP x k)).mag +
      ((mixedU x i).sub (mixedU x k)).mag) +
  2 * (linear m)^2 * ((x.c k).sub (x.c i)).mag
def amountAt (m : ℤ) (x y : Frame) (i : Site) :=
  722 * (velocity m (x.p i) (y.p i) + velocity m (x.u i) (y.u i) +
         velocity m (x.c i) (y.c i)) +
  potential m (x.p i) (x.u i) (x.c i) +
  weighted fun j => linkN m x i (nb i j)

def costN (m : ℤ) (x y : Frame) := region (amountAt m x y)
def price (m : ℤ) (x y : Bool → Frame) := costN m (x true) (y true) - costN m (x false) (y false)

/-- Bounds on weighted magnitude differences with *both* signs of every
directed bond. No positive-part convention. -/
def ceilingN (a b : Site → G) := region fun i =>
  weighted fun j => high (a i) (b i) - low (a (nb i j)) (b (nb i j))
def cap (x : Bool → Frame) := ceilingN (x false).c (x true).c
def floorN (x : Bool → Frame) := -ceilingN (x true).c (x false).c

end Dent.WakeTest.Budget
