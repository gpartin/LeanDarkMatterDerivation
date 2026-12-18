/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowCone

noncomputable section
namespace Dent.Rows
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (Pattern standing travel EqualAt clip tick_eq record inward bond_same)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

open Dent.Compact (spot pair)

def old : Bands := ⟨fun _ => 0,fun x => -I*pair x,fun _ => 19,fun _ => 19⟩
def start (s : Bool) : Bands := ⟨if s then spot else fun _ => 0,pair,fun _ => 19,fun _ => 19⟩
def run (d : ℕ) (e : Mode) (s : Bool) := trial d e old (start s)
def track (e : Mode) (s : Bool) := bands e.k old (start s)

theorem first (d e f s t) : run d e s 0 = run d f t 0 := by
  simp [run,trial,history,clip,weave,old,waveRow]

theorem start_data (d e s i) :
    (run d e s 0).p i = 0 ∧
    (run d e s 1).p i = (if inside d i then (start s).p (i 0)*fac 0 e i else 0) ∧
    (run d e s 0).u i = -I*(run d e s 1).u i ∧
    (run d e s 1).u i = (if inside d i then pair (i 0)*fac 1 evenMode i else 0) ∧
    (run d e s 0).c i = 19 ∧ (run d e s 1).c i = 19 := by
  by_cases b : inside d i <;> simp [run,trial,history,clip,weave,old,start,waveRow,sheet,b,mul_assoc]

theorem same_energy (d e f i) :
    nativeEnergy (fields (run d e true 0)) (fields (run d e true 1)) i =
      nativeEnergy (fields (run d f true 0)) (fields (run d f true 1)) i := by
  have a := start_data d e true i
  have b := start_data d f true i
  rw [first d e f true true,WakeTest.Budget.transverse,WakeTest.Budget.transverse]
  rw [b.1,a.2.1,b.2.1,a.2.2.2.1,b.2.2.2.1,a.2.2.2.2.2,b.2.2.2.2.2]
  simp only [sub_zero]
  by_cases j : inside d i
  · simp only [ite_eq_left j]
    by_cases k : i 1 % 2 = 0
    · rw [power _ _ (fac_norm e i k),power _ _ (fac_norm f i k)]
    · rw [inactive e i k,inactive f i k]
  · simp only [ite_eq_right j]

theorem same_charge (d e i) :
    charge (row (run d e true 0)) (row (run d e true 1)) i = 0 := by
  simp [charge,row,(start_data d e true i).1]

def south : Site := nb O 5
def amp (n) := (track (twist travel) true n).a 0 * (track (twist travel) true n).p 0

theorem current (d n : ℕ) (kn : 1+n ≤ d) :
    outflux h (row (run d (twist travel) true n)) O 5 = h^2*(2/361)*2 * wt (amp n) ∧
    outflux h (row (run d (twist standing) true n)) O 5 = 0 := by
  have o : inside 0 O := by intro a;simp [O]
  have m (e : Pattern) :
      outflux h (row (run d (twist e) true n)) O 5 =
      h^2*(2/361)*2 * (star (amp n * e.f (-1))*amp n).im := by
    have x := core d (twist e) old (start true) n (by omega) o
    have y := core d (twist e) old (start true) n kn (outer o 5)
    simp only [run,outflux,area,row,x.1,x.2.2,y.1,y.2.2]
    simp only [weave,waveRow,fac,sheet,
      show O 0 = 0 by rfl,show O 1 = 0 by rfl,show O 2 = 0 by rfl,
      show nb O 5 0 = 0 by rfl,show nb O 5 1 = 0 by rfl,show nb O 5 2 = -1 by rfl,
      show standing.f 0 = 1 by rfl,mask,show (0:ℤ)%2 = 0 by rfl,ite_true,
      twist,e.base,mul_one,one_mul,show c19Weight 5 = 2 by rfl,amp,track,mul_assoc]
  rw [m,m,show standing.f (-1) = -1 by rfl,show travel.f (-1) = -I by simp [travel]]
  generalize amp n = z
  simp [wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring_nf
  simp

end Dent.Rows
