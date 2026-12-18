/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.LiveScale

noncomputable section
namespace Dent.WakeTest.Scale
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

/-- A separate calibration on the original probe-only layers. The phase
is the zero-gradient linear mode at h = 1/19, with arbitrary amplitude. -/
def phase : ℂ := ⟨1/2, Real.sqrt 3/2⟩
def past (a : ℝ) : Duo := { initial false true with p := fun _ => a*phase }
def present (a : ℝ) : Duo := { prior false with p := fun _ => a }
def future (a : ℝ) := tick (past a) (present a)
theorem reference_free (a : ℝ) :
    Stage1.FreelyEvolves h (fun n => fields (history (past a) (present a) n)) :=
  coupled_free _ _

theorem zero_reference :
    history (past 0) (present 0) = field false := by
  have x : past 0 = initial false true := by
    simp [past,initial,prior]
  have y : present 0 = prior false := by simp [present,prior]
  rw [x,y];rfl

theorem mode : wt phase = 1 ∧ star phase - 2 + phase = -(h:ℂ)^2*361 := by
  have k := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · simp only [phase,wt,Complex.normSq_apply];nlinarith
  · apply Complex.ext <;> norm_num [phase,h,Complex.div_re,Complex.div_im]

theorem quiet : oldU R = 0 ∧ pad R = 0 := by
  simp [oldU,pad,R_ne,Ne.symm wr]

theorem area_flat (a : ℝ) : lap (area (row (present a))) R = 0 := by
  simp [lap,area,row,present,prior,scalarC19Laplacian]

theorem samples (a : ℝ) :
    (future a).p R = a*star phase - (a:ℂ)^3/361 ∧
    (future a).u R = 0 ∧ (future a).c R = 19 - (a:ℂ)^2/19 := by
  have za : wt (a:ℂ) = a^2 := by simp [wt,Complex.normSq_apply];ring
  have q : (future 0).u R = 0 := by
    change (history (past 0) (present 0) 2).u R = 0
    rw [zero_reference,second];simp [Y,sample,sense,quiet.2]
  have c : lap (present a).c R = 0 := by
    simp [lap,scalarC19Laplacian,present,prior]
  have z : wt (19:ℂ) = 361 := by norm_num [wt,Complex.normSq_apply]
  have u : (present a).u R = 0 := quiet.1
  refine ⟨?_,?_,?_⟩
  · simp only [future,tick,left,ap,area_flat,u]
    change 2*(a:ℂ) - a*phase + (h:ℂ)^2 *
      (-((wt 19 + wt a:ℝ):ℂ)*a - 2/361*star (19:ℂ)*0 - (wt 0:ℂ)*a) = _
    have ph : star phase = 1 - phase := by
      have k := mode.2
      norm_num [h] at k
      change star phase - 2 + phase = -1 at k
      linear_combination k
    simp [z,za,ph,h,show wt 0 = 0 by simp [wt]];ring
  · rw [← q]
    change 2*oldU R - (initial false true).u R + (h:ℂ)^2 *
      (ap (probe (prior false)) R - (wt a:ℂ)*oldU R) =
      2*oldU R - (initial false true).u R + (h:ℂ)^2 *
      (ap (probe (prior false)) R - (wt (0:ℝ):ℂ)*oldU R)
    rw [quiet.1];ring
  · simp only [future,tick,reaction,ac,area_flat,u,show lap (row (present a)).c R = 0 from c]
    simp [past,initial,present,prior,row,h,wt,Complex.normSq_apply];ring

def added (a : ℝ) :=
  nativeEnergy (fields (present a)) (fields (future a)) R -
  nativeEnergy (fields (present 0)) (fields (future 0)) R

theorem energy_ref (a : ℝ) : added a = 361*a^2 + 5/4*a^4 + a^6/722 := by
  have e (b : ℝ) : nativeEnergy (fields (present b)) (fields (future b)) R =
      (wt (b*star phase - (b:ℂ)^3/361 - b) + wt (-(b:ℂ)^2/19))/(2*(1/19:ℝ)^2) +
        (361*b^2/2 + b^4/4) +
        ∑ j, c19Weight j * (wt (area (probe (prior false)) R -
          area (probe (prior false)) (nb R j))/722) := by
    obtain ⟨p,u,c⟩ := samples b
    rw [Budget.transverse,p,u,c]
    have z : (present b).u R = 0 := quiet.1
    rw [z]
    have q (i) : area (row (present b)) i = 19*b := rfl
    have f : probe (present b) = probe (prior false) := rfl
    have t (i) : (present b).c i = 19 := rfl
    simp only [q,f,t,show (present b).p R = b from rfl,sub_self,show (19:ℂ) - (b:ℂ)^2/19 - 19 = -(b:ℂ)^2/19 by ring,
      zero_div,show wt 0 = 0 by simp [wt],show wt 19 = 361 by norm_num [wt,Complex.normSq_apply],
      show wt (b:ℂ) = b^2 by simp [wt,Complex.normSq_apply];ring,zero_add,add_zero]
    ring
  rw [added,e,e,add_sub_add_right_eq_sub]
  have k := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp [wt,phase,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_succ]
  ring_nf
  rw [k];ring

theorem load_ref (a : ℝ) : loading (present a) R = 361*a^2 := by
  rw [loading,area_flat,show (present a).u R = 0 from quiet.1]
  simp [present,prior,probe,area,quiet.1,wt,Complex.normSq_apply];ring

/-- The response per squared amplitude tends to the same number for
both measurements, without a coefficient chosen from the moving data. -/
theorem weak :
    Filter.Tendsto (fun a : ℝ => added a / a^2) (𝓝[≠] 0) (𝓝 361) ∧
    ∀ a : ℝ, loading (present a) R = 361*a^2 := by
  refine ⟨?_,load_ref⟩
  have h₀ : Continuous (fun a : ℝ => 361 + 5/4*a^2 + a^4/722) := by fun_prop
  have t : Filter.Tendsto (fun a : ℝ => 361 + 5/4*a^2 + a^4/722) (𝓝[≠] 0) (𝓝 361) := by
    simpa using (h₀.continuousAt (x := 0)).continuousWithinAt (s := {0}ᶜ)
      |>.tendsto
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have n : a ≠ 0 := ha
  rw [energy_ref]
  field_simp

end Dent.WakeTest.Scale
