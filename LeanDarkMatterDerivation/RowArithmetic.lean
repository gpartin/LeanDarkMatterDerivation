/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowLaw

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

abbrev GP := ℤ → G
def E (m : ℤ) (a : GP) (p : Profile) := ∀ x, (a x).val = m*p x

def adj (v : GP) (x : ℤ) := (v (x + -1)).add (v (x+1))
def axial (k : ℤ) (v : GP) (x : ℤ) :=
  (scale (24-2*k) (v x)).sub (scale (2+k) (adj v x))
def springN (a b : GP) (x : ℤ) :=
  (((scale 20 (a x)).sub (scale 4 (adj a x))).sub (scale 8 (b x))).sub (scale 2 (adj b x))
def mixed (a p : GP) : GP := fun x => (a x).mul (p x)

variable {m : ℤ} {A B P U : GP} {a b p u : Profile}

theorem spring_ok (ha : E m A a) (hb : E m B b) (x) :
    (springN A B x).val = m*spring a b x := by
  simp only [springN,minus,scalar,adj,plus,ha _,hb _,spring,sides];push_cast;ring

theorem axial_ok (ha : E m A a) (hp : E m P p) (k x) :
    (axial k (mixed A P) x).val = (m:ℂ)^2*line k (a*p) x := by
  simp only [axial,minus,scalar,adj,plus,mixed,times,ha _,hp _,line,sides,Pi.mul_apply]
  push_cast;ring

def nextP (m k : ℤ) (o p a : GP) (x : ℤ) :=
  probeNum m (o x) zero (p x) (a x) (axial k (mixed a p) x)
def nextC (m k : ℤ) (o p a b : GP) (x : ℤ) :=
  chiNum m (o x) (p x) zero (a x) (axial k (mixed a p) x) zero (springN a b x)

theorem p_ok (hu : E m U u) (hp : E m P p) (ha : E m A a) (k : ℤ) :
    E (denominator m) (nextP m k U P A)
      (fun x => 2*p x-u x+(h:ℂ)^2*kick k p a x) := by
  intro x
  simp only [nextP,probeNum,minus,scalar,times,barred,linear,localTerm,areaTerm,denominator,
    show zero.mag = 0 by rfl,axial_ok ha hp,hu x,kick,h]
  push_cast
  rw [size_enc _ _ _ (hp x),size_enc _ _ _ (ha x),ha x,hp x,star_mul,star_intCast]
  ring

set_option maxHeartbeats 1200000 in
theorem c_ok (hu : E m U u) (hp : E m P p) (ha : E m A a) (hb : E m B b) (k : ℤ) :
    E (denominator m) (nextC m k U P A B)
      (fun x => 2*a x-u x+(h:ℂ)^2*recoil k p a b x) := by
  intro x
  simp only [nextC,chiNum,minus,plus,scalar,times,barred,linear,localTerm,areaTerm,denominator,
    show zero.mag = 0 by rfl,show zero.val = 0 by simp [zero,val_eq],axial_ok ha hp,
    spring_ok ha hb,hu x,recoil,h]
  push_cast
  rw [size_enc _ _ _ (hp x),size_enc _ _ _ (ha x),ha x,hp x]
  simp only [star_mul,star_intCast]
  ring

end Dent.Rows
