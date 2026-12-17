/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Interface

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Filter
def Smooth (v : ℝ → Duo) : Prop := ∀ i,
  Continuous (fun t => (v t).p i) ∧ Continuous (fun t => (v t).u i) ∧
  Continuous (fun t => (v t).c i)

theorem lap_cont {f : ℝ → Field} (hf : ∀ i, Continuous (fun t => f t i)) (i : Site) :
    Continuous (fun t => lap (f t) i) := by
  simp only [mean_lap]
  apply (continuous_const.mul (hf i)).sub
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (hf _)

theorem both_cont {y : ℝ → Duo} (a : Smooth y) i :
    Continuous (fun t => lap (area (row (y t))) i) ∧
    Continuous (fun t => lap (area (probe (y t))) i) ∧
    Continuous (fun t => lap (y t).c i) :=
  ⟨lap_cont (f := fun t => area (row (y t))) (fun j => (a j).2.2.mul (a j).1) i,
   lap_cont (f := fun t => area (probe (y t))) (fun j => (a j).2.2.mul (a j).2.1) i,
   lap_cont (f := fun t => (y t).c) (fun j => (a j).2.2) i⟩

@[fun_prop] theorem wt_cont : Continuous wt := by
  unfold wt
  exact Complex.continuous_normSq

theorem react_cont {y : ℝ → Duo} (a : Smooth y) i :
    Continuous (fun t => reaction (y t) i) := by
  obtain ⟨p,u,c⟩ := a i
  obtain ⟨g,l,r⟩ := both_cont a i
  simp only [reaction,ac]
  simp only [row,probe] at g l ⊢
  fun_prop

theorem next_cont {x y : ℝ → Duo} (a : Smooth x) (b : Smooth y) :
    Smooth (fun t => tick (x t) (y t)) := by
  intro i
  obtain ⟨p,u,c⟩ := a i
  obtain ⟨q,v,d⟩ := b i
  obtain ⟨g,l,_⟩ := both_cont b i
  have j := react_cont b i
  simp only [tick,left,right,ap]
  simp only [row,probe] at g l ⊢
  exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

variable (d : ProfileData)
def test (t : ℝ) := history (prev d t) (mid d t)
theorem starts (n k) : Smooth (fun t => start d t n k) := by
  intro i
  simp only [start,flat,amp]
  split <;> exact ⟨continuous_const,by fun_prop,continuous_const⟩

theorem test_cont (n) : Smooth (fun t => test d t n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact starts d 0 (-I)
  | one => exact starts d 1 1
  | more n a b =>
    simp only [test,history]
    exact next_cont a b

def embed (s : Slice) : Duo := ⟨s.p,fun _ => 0,s.c⟩

theorem exact_tick (x y) : tick (embed x) (embed y) = embed (step h x y) := by
  have e : (fun i => right (embed y) i) = (fun _ => 0) := by
    funext i
    simp [right,embed,ap,probe,area,lap,scalarC19Laplacian]
  have f (i) : right (embed y) i = 0 := congrFun e i
  simp only [tick,f]
  simp [embed,step,left,row,reaction,wt]

theorem unprobed (n) : test d 0 n = embed (medium d n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [test,history,prev,start,embed,amp];rfl
  | one => simp [test,history,mid,start,embed,amp];rfl
  | more n a b =>
    change tick (test d 0 n) (test d 0 (n+1)) = _
    rw [a,b,exact_tick,← recurrence]

end Dent.Sheets
