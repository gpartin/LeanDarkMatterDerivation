/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingBudget

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2
open Dent.Inference.Region (enclosed ball emitted member)

def readingAt (a b : ℂ) (i : Site) :=
  observedSheet (second a b) i - observedSheet (second 0 0) i

def inferred (a b : ℂ) := enclosed ball (readingAt a b)
def depth : ℝ := 409/(6859*χref)

theorem clock_profile (a b : ℂ) (ha : wt a = 1) (hb : wt b = 1) (i : Site) :
    readingAt a b i = depth*(M i:ℝ) := by
  have e := (response a b 1 ha hb i).2
  have z : wt 0 = 0 := by simp [wt]
  have f := (response 0 0 0 z z i).2
  simp only [readingAt,observedSheet,clock,V37CycleClockLoad.clock,V37CycleClockLoad.y,
    fields,e,f,den_c]
  by_cases u : onRing i
  · have v := (ring_data a b 1 ha hb i u).1
    have c : C 1 i = ((19-409/6859:ℝ):ℂ) := by
      simp [C,dent,(empty _ (distinct u)).1,v]
    have d : C 0 i = ((19:ℝ):ℂ) := by simp [C,dent,(empty _ (distinct u)).1]
    rw [c,d,v]
    simp only [wt,Complex.normSq_ofReal,← pow_two]
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 19-409/6859),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 19)]
    norm_num [V37Substrate.chi0,depth]
  · simp [C,uncovered i u]

theorem in_ball (i : Site) (u : onRing i) : i ∈ ball := by
  rcases u with e|e|e|e <;> rw [e]
  · rw [show east = nb O 0 by funext j;fin_cases j <;> rfl]; exact member 0
  · rw [show west = nb O 1 by funext j;fin_cases j <;> rfl]; exact member 1
  · rw [show north = nb O 2 by funext j;fin_cases j <;> rfl]; exact member 2
  · rw [show south = nb O 3 by funext j;fin_cases j <;> rfl]; exact member 3

theorem sum_reading (a b : ℂ) (ha : wt a = 1) (hb : wt b = 1) :
    inferred a b = 80*D*depth := by
  have e (i : Site) (g : i ∉ ball) : readingAt a b i = 0 := by
    rw [clock_profile a b ha hb i,uncovered i (fun w => g (in_ball i w))]
    simp
  rw [inferred,emitted _ e]
  simp only [clock_profile a b ha hb,mask_nb]
  norm_num [Fin.sum_univ_succ]
  ring

theorem comparison (a b : ℂ) (ha : wt a = 1) (hb : wt b = 1) :
    101 < inferred a b ∧ inferred a b < 102 ∧ 722 ≤ cost a b := by
  refine ⟨?_,?_,accounting _ _ ha hb⟩ <;>
    rw [sum_reading a b ha hb] <;> norm_num [D,depth,bath,Stage2.slope,w]

end Dent.Ring
