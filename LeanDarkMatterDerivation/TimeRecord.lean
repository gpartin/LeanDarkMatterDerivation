/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.LiveResult

noncomputable section
namespace Dent.WakeTest.Scale
open Dent.Dynamic (powerAt onsiteEnergy siteKinetic)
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

/-- One extra intensity per site and interval. This compares the same
material vector on consecutive layers, with no carrier/probe labels. -/
def beat (x y : Duo) (i : Site) :=
  wt (x.p i + y.p i) + wt (x.u i + y.u i)

def kineticData (r s : Budget.Record) (b : Site → ℝ) (i : Site) :=
  2*(r.power i + s.power i) - b i

theorem kinetic_ok (x y i) :
    kineticData (Budget.measure x) (Budget.measure y) (beat x y) i =
      wt (y.p i - x.p i) + wt (y.u i - x.u i) := by
  simp [kineticData,Budget.measure,powerAt,beat,wt,Complex.normSq_apply]
  ring

def areaData (r : Budget.Record) (c : Field) (i : Site) (j : C19Neighbor) :=
  wt (c i)*r.power i + wt (c (nb i j))*r.power (nb i j) -
    2*(star (c i)*c (nb i j)*coherence r i j).re

theorem cross (a b p q : ℂ) :
    wt (a*p-b*q) = wt a*wt p + wt b*wt q - 2*(star a*b*(star p*q)).re := by
  simp [wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem area_ok (x i j) :
    areaData (Budget.measure x) x.c i j =
      wt (area (row x) i - area (row x) (nb i j)) +
      wt (area (probe x) i - area (probe x) (nb i j)) := by
  rw [areaData,interference,mul_add,Complex.add_re]
  simp only [area,row,probe,cross,Budget.measure,powerAt]
  ring

def energyData (a : ℕ → Budget.Record) (b : ℕ → Site → ℝ) (n : ℕ) (i : Site) :=
  let c := traceC a n
  let k := kineticData (a n) (a (n+1)) (b n) i
  (k + wt (traceC a (n+1) i - c i))/(2*h^2) +
    onsiteEnergy (wt (c i)) ((a n).power i) +
    ∑ j, c19Weight j * (areaData (a n) c i j/722 + wt (c (nb i j)-c i)/2)

def beats (s n) := beat (field s n) (field s (n+1))

theorem energy_ok (s n i) :
    energyData (data s) (beats s) n i =
    nativeEnergy (fields (field s n)) (fields (field s (n+1))) i := by
  rw [Budget.transverse_energy]
  simp only [energyData,exact_trace,beats,data,kinetic_ok,area_ok,siteKinetic]
  rfl

def measuredEnergy (n) := ∑ i ∈ ball,
  (energyData (data true) (beats true) n i - energyData (data false) (beats false) n i)

theorem audit_energy (n) : measuredEnergy n = expense n := by
  simp only [measuredEnergy,energy_ok,expense]

end Dent.WakeTest.Scale
