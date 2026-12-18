/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowLaunch

noncomputable section
namespace Dent.Rows
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (Pattern standing travel EqualAt clip tick_eq record inward bond_same)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

open Dent.Compact (spot)

def bondCost (v : Duo) :=
  ∑ j, c19Weight j * wt (area (row v) O - area (row v) (nb O j)) / 722

theorem site (d : ℕ) (e : Mode) (g : 2 ≤ d) {i} (b : inside 1 i) :
    area (row (run d e true 1)) i = 19*(spot (i 0)*fac 0 e i) := by
  have x := core d e old (start true) 1 g b
  simp only [area,row,run,x.1,x.2.2]
  simp only [weave,waveRow,bands,start,ite_true,sheet,ite_self]

attribute [local irreducible] run
set_option maxHeartbeats 1500000
theorem bondFormula (d : ℕ) (e : Mode) (g : 2 ≤ d) (v : e.f 0 = 1) :
    bondCost (run d e true 1) = 10 + wt (1-e.f 1) + wt (1-e.f (-1)) := by
  have o : inside 0 O := by intro j; simp [O]
  simp only [bondCost,fun j => site d e g (outer o j),site d e g (inc o (by decide : 0 ≤ 1))]
  have step (a : ℂ) : wt (19-19*a) = 361*wt (1-a) := by
    rw [show (19:ℂ)-19*a = 19*(1-a) by ring,wt,map_mul]
    rw [show Complex.normSq 19 = 361 by norm_num [Complex.normSq_apply]];rfl
  norm_num [Fin.sum_univ_succ,c19Weight,nb,infiniteGeometry,c19Coord,O,spot,fac,mask,standing,
    v,show wt 19 = 361 by norm_num [wt,Complex.normSq_apply],step]
  ring

theorem mismatch (d : ℕ) (g : 2 ≤ d) :
    bondCost (run d (twist travel) true 1) = 14 ∧
    bondCost (run d (twist standing) true 1) = 14 ∧
    bondCost (run d evenMode true 1) = 10 := by
  rw [bondFormula d (twist travel) g travel.base,bondFormula d (twist standing) g standing.base,bondFormula d evenMode g rfl]
  norm_num [twist,travel,standing,evenMode,wt,Complex.normSq_apply]

end Dent.Rows
