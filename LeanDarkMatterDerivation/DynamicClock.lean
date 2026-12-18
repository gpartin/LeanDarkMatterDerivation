/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadVerdict

noncomputable section
namespace Dent.Dynamic
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (EqualAt clip tick_eq inward)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.WakeTest.Scale (beat loading drive live)
open Dent.WakeTest.Budget (measure)

def powerAt (y : Duo) (i : Site) := wt (y.p i) + wt (y.u i)
def dot (x y : Duo) (i : Site) :=
  (star (y.p i)*x.p i).re + (star (y.u i)*x.u i).re

/-- Consecutive material powers and the power of their coherent sum. -/
def contrast (a b e : ℝ) := (e-a-b)/2
def sample (a b c ab bc : ℝ) :=
  (2*b - contrast a b ab - contrast b c bc)/h^2 - b^2
def observed (x y z : Duo) (i : Site) :=
  sample (powerAt x i) (powerAt y i) (powerAt z i) (beat x y i) (beat y z i)

theorem pair (x y i) :
    contrast (powerAt x i) (powerAt y i) (beat x y i) = dot x y i := by
  simp [contrast,powerAt,beat,dot,wt,Complex.normSq_apply,Complex.mul_re];ring

theorem exchange (x y i) : dot x y i = dot y x i := by
  simp [dot,Complex.mul_re];ring

theorem one (a b l : ℂ) (p q : ℝ) :
    (star a * (-((p+q:ℝ):ℂ)*a - 2/361 * star b * l)).re =
      -(p+q)*wt a - 2/361*(star (b*a)*l).re := by
  have e : star a * (-((p+q:ℝ):ℂ)*a - 2/361 * star b * l) =
      -((p+q:ℝ):ℂ)*((wt a:ℝ):ℂ) - 2/361*(star (b*a)*l) := by
    rw [← Sheets.sq,star_mul];ring
  rw [e]
  simp [Complex.mul_re]

theorem acceleration (v : Duo) i :
    (star (v.p i)*left v i).re + (star (v.u i)*right v i).re =
      -loading v i - (powerAt v i)^2 := by
  have p : left v i = -((wt (v.c i)+powerAt v i:ℝ):ℂ)*v.p i -
      2/361*star (v.c i)*lap (area (row v)) i := by
    simp only [left,ap,row,powerAt];push_cast;ring
  have u : right v i = -((wt (v.c i)+powerAt v i:ℝ):ℂ)*v.u i -
      2/361*star (v.c i)*lap (area (probe v)) i := by
    simp only [right,ap,probe,powerAt];push_cast;ring
  rw [p,u,one,one]
  simp only [loading,powerAt,area,row,probe];ring

theorem readout (x y : Duo) i :
    observed x y (tick x y) i = loading y i := by
  rw [observed,sample,pair,pair,exchange y]
  have e : dot (tick x y) y i = 2*powerAt y i-dot x y i+
      h^2*((star (y.p i)*left y i).re + (star (y.u i)*right y i).re) := by
    simp [pow_two,dot,tick,powerAt,wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im];ring
  rw [e,acceleration,h];ring

theorem clocks (x y : Duo) i :
    observed x y (tick x y) i = drive x.c y.c (tick x y).c i := by
  rw [readout,WakeTest.Scale.live]

def endpoint (x y : Duo) (i : Site) := (powerAt y i-dot x y i)/(2*h^2)
def motion (y z : Duo) i := (wt (z.p i-y.p i) + wt (z.u i-y.u i))/(2*h^2)

theorem endpoint_identity (x y z : Duo) i :
    observed x y z i/2 - motion y z i =
      endpoint x y i - endpoint y z i - (powerAt y i)^2/2 := by
  rw [observed,sample,pair,pair]
  simp [motion,endpoint,h,powerAt,dot,wt,Complex.normSq_apply,Complex.mul_re];ring

end Dent.Dynamic
