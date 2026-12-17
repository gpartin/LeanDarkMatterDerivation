/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingSource

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


/-- Integer stencil on spatial masks only. -/
abbrev Mask := Site → ℤ
def stencil (f : Mask) (i : Site) := 24*f i - (
    2*f (nb i 0) +
    2*f (nb i 1) + 2*f (nb i 2) + 2*f (nb i 3) + 2*f (nb i 4) + 2*f (nb i 5) +
    f (nb i 6) + f (nb i 7) + f (nb i 8) + f (nb i 9) + f (nb i 10) +
    f (nb i 11) +
    f (nb i 12) + f (nb i 13) + f (nb i 14) + f (nb i 15) +
    f (nb i 16) + f (nb i 17))

def castM (f : Mask) : Field := fun i => (f i : ℂ)
theorem stencil_ok (f : Mask) (i) :
    lap (castM f) i = (stencil f i : ℂ) := by
  rw [mean_lap]
  norm_num [Fin.sum_univ_succ,c19Weight,stencil,castM]
  ring

def delta (j : Site) : Mask := fun i => if i = j then 1 else 0
def X : Mask := delta east - delta west
def Y : Mask := delta north - delta south
def S : Mask := delta near + delta far
def M : Mask := delta east + delta west + delta north + delta south
def corner : Site := ![1,1,0]

theorem masks (i : Site) (a b : ℂ) :
    carrier a b i = a * (X i:ℂ) + b * (Y i:ℂ) ∧ sensor i = (S i:ℂ) := by
  simp [carrier,atSite,X,Y,delta,sensor,S]

theorem lap_pair (f g : Field) (a b : ℂ) (i) :
    lap (fun j => a*f j + b*g j) i = a*lap f i + b*lap g i := by
  simp only [mean_lap,mul_sub,Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_left_comm a,mul_left_comm b]
  ring

theorem lap_scale (f : Field) (a : ℂ) (i) :
    lap (fun j => a*f j) i = a*lap f i := by
  simpa using lap_pair f f a 0 i

theorem lap_carrier (a b : ℂ) (i) :
    lap (carrier a b) i = a*(stencil X i:ℂ)+b*(stencil Y i:ℂ) := by
  have e : carrier a b = fun i => a*castM X i + b*castM Y i := funext fun i => (masks i a b).1
  rw [e,lap_pair,stencil_ok,stencil_ok]

theorem lap_sensor (i) : lap sensor i = (stencil S i:ℂ) := by
  have e : sensor = castM S := funext fun i => (masks i 0 0).2
  rw [e,stencil_ok]

set_option maxHeartbeats 1600000 in
theorem spatial :
    (stencil X east = 24 ∧ stencil Y east = 0 ∧
     stencil X west = -24 ∧ stencil Y west = 0 ∧
     stencil X north = 0 ∧ stencil Y north = 24 ∧
     stencil X south = 0 ∧ stencil Y south = -24) ∧
    (stencil S east = -1 ∧ stencil S west = -1 ∧ stencil S north = -1 ∧ stencil S south = -1) ∧
    (stencil S near = 22 ∧ stencil S far = 22 ∧ stencil M near = -4 ∧ stencil M far = 0) ∧
    (stencil X corner = -2 ∧ stencil Y corner = -2) := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem twice :
    stencil (stencil S) near = 532 ∧ stencil (stencil S) far = 532 := by decide +kernel

end Dent.Ring
