/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.WakeSource

noncomputable section
namespace Dent.WakeTest
open Dent.Ring.Return
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


/-- s includes the moving carrier. l includes the probe's preceding load.
k retains the prior source phase shift in the probe. -/
def prior (s : Bool) : Duo := ⟨if s then wave else fun _ => 0,oldU,fun _ => 19⟩
def sense (k : Bool) (i : Site) := pad i + if k ∧ i = O then I/361 else 0
def medium (s l : Bool) (i : Site) :=
  (if s then (released 0).c i else 19) - if l then 405/6859*pad i else 0
def sample (s l k : Bool) : Duo :=
  ⟨if s then (released 0).p else fun _ => 0,sense k,medium s l⟩
def next (s l k : Bool) := tick (prior s) (sample s l k)

/-- Match the outgoing carrier in both probe trials. The adjustment to
the older carrier layer is parallel to it, preserving the phase charge.
For same=true the older probe is identical with or without the source. -/
def initial (s same : Bool) : Duo :=
  let y := prior s
  ⟨fun i => (if s then (launch 0).p i else 0) - (h:ℂ)^2*(wt (oldU i):ℂ)*y.p i,
   fun i => 2*oldU i + (h:ℂ)^2*ap (probe y) i - pad i +
     if same then 0 else (h:ℂ)^2*(wt (y.p i):ℂ)*I*pad i,
   fun _ => 19⟩

theorem same_probe :
    (initial true true).u = (initial false true).u ∧ (prior true).u = (prior false).u := by
  constructor <;> rfl

theorem p_launch (s same : Bool) (i : Site) :
    (tick (initial s same) (prior s)).p i = (sample s true (s && same)).p i := by
  have a : (tick (initial s same) (prior s)).p i =
      (step h (if s then launch 0 else vac) (row (prior s))).p i := by
    cases s <;> simp only [tick,left,initial,step,row,prior,vac,ite_true,ite_false,Bool.false_eq_true] <;> ring
  rw [a]; cases s
  · change (step h vac vac).p i = 0
    rw [resting]; rfl
  · rfl

theorem shift (i : Site) :
    (h:ℂ)^2*(wt (wave i):ℂ)*I*pad i = if i = O then I/361 else 0 := by
  by_cases o : i = O
  · norm_num [o,pad,h,wt];ring
  by_cases w : i = W
  · simp [wave,w,wo,wr,wt]
  · simp [o,pad,w]

theorem u_launch (s same : Bool) (i : Site) :
    (tick (initial s same) (prior s)).u i = (sample s true (s && same)).u i := by
  have m : (h:ℂ)^2*(wt ((prior s).p i):ℂ)*I*pad i =
      if s ∧ i = O then I/361 else 0 := by
    cases s
    · simp [prior,wt]
    · simpa only [prior,ite_true,true_and] using shift i
  simp only [tick,right,initial,sample,sense]
  rw [show (prior s).u i = -I * pad i from rfl]
  unfold oldU
  cases same <;> simp only [Bool.and_true,Bool.and_false,Bool.false_eq_true,false_and,
    ite_true,ite_false]
  · ring
  · rw [← m];ring

theorem c_launch (s same : Bool) (i : Site) :
    (tick (initial s same) (prior s)).c i = (sample s true (s && same)).c i := by
  have a : (tick (initial s same) (prior s)).c i =
      (step h (if s then launch 0 else vac) (row (prior s))).c i - 405/6859*pad i := by
    rw [← probeLoad i]
    have t : (if s then launch 0 else vac).c i = 19 := by cases s <;> rfl
    rw [show (fun j => 19 * oldU j) = area (probe (prior s)) by rfl]
    simp only [tick,reaction,step,t,initial,row]
    simp only [prior];ring
  rw [a]
  cases s
  · change (step h vac vac).c i - _ = 19 - _
    rw [resting];rfl
  · rfl

theorem prepared (s same : Bool) :
    tick (initial s same) (prior s) = sample s true (s && same) := by
  have ext (x y : Duo) (p : x.p = y.p) (u : x.u = y.u) (c : x.c = y.c) : x = y := by
    cases x; cases y; congr
  exact ext _ _ (funext (p_launch s same)) (funext (u_launch s same))
    (funext (c_launch s same))

def runProbe (s same : Bool) := history (initial s same) (prior s)

theorem free_launch (s same : Bool) :
    Stage1.FreelyEvolves h (fun n => fields (runProbe s same n)) ∧
    (∀ i, (runProbe s same 0).c i = 19 ∧ (runProbe s same 1).c i = 19) ∧
    runProbe s same 2 = sample s true (s && same) ∧
    runProbe s same 3 = next s true (s && same) := by
  refine ⟨coupled_free _ _,fun _ => ⟨rfl,rfl⟩,prepared s same,?_⟩
  change tick (prior s) (tick (initial s same) (prior s)) = _
  rw [prepared];rfl

end Dent.WakeTest
