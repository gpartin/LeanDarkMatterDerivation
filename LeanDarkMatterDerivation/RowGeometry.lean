/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CalibrationVerdict

noncomputable section
namespace Dent.Rows
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (Pattern standing travel EqualAt clip tick_eq record inward bond_same)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

structure Mode where
  f : ℤ → ℂ
  k : ℂ
  unit : ∀ z, wt (f z) = 1
  pair : ∀ z, f (z + -1) + f (z+1) = k * f z

def twist (e : Pattern) : Mode :=
  ⟨e.f,0,e.unit,fun z => by rw [e.swap];ring⟩

def evenMode : Mode := ⟨fun _ => 1,2,fun _ => by norm_num [wt],fun _ => by ring⟩

def mask (m y : ℤ) := if y%2 = m then standing.f y else 0

theorem opposed (m y : ℤ) : mask m (y + -1) = -mask m (y+1) := by
  unfold mask
  rw [show (y + -1)%2 = (y+1)%2 by omega,standing.swap]
  split <;> simp

def fac (m : ℤ) (e : Mode) (i : Site) := mask m (i 1)*e.f (i 2)
def waveRow (m : ℤ) (e : Mode) (v : Profile) : Field := fun i => v (i 0)*fac m e i
def sides (v : Profile) (x : ℤ) := v (x + -1)+v (x+1)
def line (k : ℂ) (v : Profile) (x : ℤ) :=
  (24-2*k)*v x - (2+k)*sides v x
def sheet (u v : Profile) : Field := fun i => if i 1 % 2 = 0 then u (i 0) else v (i 0)
def spring (u v : Profile) (x : ℤ) :=
  20*u x - 4*sides u x - 8*v x - 2*sides v x

set_option maxHeartbeats 2300000
theorem lap_wave (m : ℤ) (e : Mode) (v : Profile) (i : Site) :
    lap (waveRow m e v) i = line e.k v (i 0)*fac m e i := by
  have a : e.f (i 2 + -1) = e.k * e.f (i 2) - e.f (i 2+1) :=
    eq_sub_of_add_eq (e.pair _)
  rw [mean_lap]
  norm_num [nb,infiniteGeometry,c19Coord,c19Weight,Fin.sum_univ_succ,waveRow,line,sides,fac,opposed,a]
  ring

theorem lap_sheet (u v : Profile) (i : Site) :
    lap (sheet u v) i = sheet (spring u v) (spring v u) i := by
  rw [mean_lap]
  by_cases b : i 1 % 2 = 0
  · have l : 2 ∣ i 1 := by omega
    have g : ¬ 2 ∣ (i 1 + -1) := by omega
    have k : ¬ 2 ∣ (i 1 + 1) := by omega
    norm_num [nb,infiniteGeometry,c19Coord,c19Weight,Fin.sum_univ_succ,sheet,spring,sides,b,g,k,l]
    ring
  · have l : ¬ 2 ∣ i 1 := by omega
    have g : 2 ∣ (i 1 + -1) := by omega
    have k : 2 ∣ (i 1 + 1) := by omega
    norm_num [nb,infiniteGeometry,c19Coord,c19Weight,Fin.sum_univ_succ,sheet,spring,sides,b,g,k,l]
    ring

theorem fac_norm {m : ℤ} (e : Mode) (i : Site) (a : i 1 % 2 = m) :
    wt (fac m e i) = 1 := by
  rw [fac,mask,ite_eq_left a,wt,map_mul]
  exact (congrArg₂ (· * ·) (standing.unit _) (e.unit _)).trans (one_mul _)

theorem inactive {m : ℤ} (e : Mode) (i : Site) (a : i 1 % 2 ≠ m) :
    fac m e i = 0 := by simp [fac,mask,a]

end Dent.Rows
