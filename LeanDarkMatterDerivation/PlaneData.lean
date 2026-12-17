/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReturnResult

noncomputable section
namespace Dent.Ring.Plane
open Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G

/-- Share identical stencil arguments during kernel reduction. The fallback
preserves the original value for every integer outside the small cache. -/
def key : List ℤ → ℤ → (ℤ → G) → G
  | [], x, k => k x
  | a :: l, x, k => if x = a then k a else key l x k

theorem key_id (l : List ℤ) (x : ℤ) (k : ℤ → G) : key l x k = k x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [key,ih]
    by_cases g : x = a <;> simp [g]

def keys : List ℤ := [0,1,2,-1,-2,3,-3,4,-4,5,-5,6,-6]
def share (g : Site → G) (i : Site) :=
  key keys (i 0) fun x => key keys (i 1) fun y => key keys (i 2) fun z => g ![x,y,z]

theorem share_id (g : Site → G) : share g = g := by
  funext i
  rw [share,key_id,key_id,key_id]
  congr 1
  funext j;fin_cases j <;> rfl

def P (b : G) := share (maskP b)
def U₂ := share maskU
def C₂ := share maskC
def A₂ (b : G) := share fun i => (C₂ i).mul (P b i)
def B₂ := share fun i => (C₂ i).mul (U₂ i)

def P₃ (b : G) := share fun i =>
  probeNum d (scale d ((scale (X i) one).add (scale (Y i) b))) (U₂ i)
    (P b i) (C₂ i) (diff (A₂ b) i)
def U₃ (b : G) := share fun i =>
  probeNum d (scale (d*S i) one) (P b i) (U₂ i) (C₂ i) (diff B₂ i)
def C₃ (b : G) := share fun i =>
  chiNum d (scale (19*d) one) (P b i) (U₂ i) (C₂ i)
    (diff (A₂ b) i) (diff B₂ i) (diff C₂ i)
def A₃ (b : G) := share fun i => (C₃ b i).mul (P₃ b i)
def B₃ (b : G) := share fun i => (C₃ b i).mul (U₃ b i)

def U₄ (b : G) (i : Site) :=
  probeNum e (scale grow (U₂ i)) (P₃ b i) (U₃ b i) (C₃ b i) (diff (B₃ b) i)
def C₄ (b : G) (i : Site) :=
  chiNum e (scale grow (C₂ i)) (P₃ b i) (U₃ b i) (C₃ b i)
    (diff (A₃ b) i) (diff (B₃ b) i) (diff (C₃ b) i)
def B₄ (b : G) := share fun i => (C₄ b i).mul (U₄ b i)

/-- Positive points downwards, towards the source. -/
def pair (g : Site → G) (i : Site) (j : C19Neighbor) : ℤ :=
  -2 * ((g (nb i j)).bar.mul (g i)).y
def column (g : Site → G) (x y : ℤ) :=
  let a := pair g ![x,y,1]
  2*a 4 + a 11 + a 13 + a 15 + a 17
def seven (g : ℤ → ℤ) := g (-3) + g (-2) + g (-1) + g 0 + g 1 + g 2 + g 3
def total (g : Site → G) := seven fun x => seven (column g x)
def sum3 (b : G) := total (B₃ b)
def sum4 (b : G) := total (B₄ b)

end Dent.Ring.Plane
