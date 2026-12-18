/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.SpatialScale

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

/-- Two independently free controls for the meaning of the radial signal.
Only the older carrier changes sign. The probe stays the Stage 3 probe. -/
def earlier (b : ℝ) : Duo := { past 0 with p := fun _ => b }
def later (b : ℝ) := tick (earlier b) (present 1)
def extra (b : ℝ) :=
  nativeEnergy (fields (present 1)) (fields (later b)) R -
    nativeEnergy (fields (present 0)) (fields (future 0)) R

theorem twin_free (b : ℝ) :
    Stage1.FreelyEvolves h (fun n => fields (history (earlier b) (present 1) n)) :=
  coupled_free _ _

theorem same_record (b : ℝ) :
    Budget.measure (earlier b) = Budget.measure (earlier (-b)) ∧
    (earlier b).c = (earlier (-b)).c ∧ (later b).c = (later (-b)).c ∧
    (later b).u = (later (-b)).u := by
  refine ⟨?_,rfl,rfl,rfl⟩
  have neg (x : ℂ) : wt (-x) = wt x := by simp [wt]
  have q (i) : (earlier (-b)).p i = -(earlier b).p i := Complex.ofReal_neg _
  have u : (earlier (-b)).u = (earlier b).u := rfl
  have power : Dynamic.powerAt (earlier (-b)) = Dynamic.powerAt (earlier b) := by
    funext i
    simp only [Dynamic.powerAt, q, u, neg]
  simp only [Budget.measure, power, q, u, ← neg_add, mul_neg,
    show ∀ x y : ℂ, -x - -y = -(x-y) from fun x y => by ring, neg]

theorem twin_p (b : ℝ) : (later b).p R = 1 - b - 1/361 := by
  simp only [later,tick,left,ap,area_flat,show (present 1).u R = 0 from quiet.1]
  simp [earlier,present,h,row,prior,wt,Complex.normSq_apply];ring

theorem twin_energy (b : ℝ) :
    extra b = 725/4 + 361/2*(b + 1/361)^2 := by
  have k := energy_ref 1
  have t : extra b - added 1 =
      (wt ((later b).p R-1) - wt ((future 1).p R-1))/(2*(1/19:ℝ)^2) := by
    rw [extra,added,sub_sub_sub_cancel_right,Budget.transverse,Budget.transverse]
    rw [show (later b).u = (future 1).u from rfl,show (later b).c = (future 1).c from rfl,
      show (present 1).p R = 1 by simp [present]]
    ring
  rw [twin_p,(samples 1).1,k] at t
  have q := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp [wt,phase,Complex.normSq_apply] at t
  ring_nf at t
  rw [q] at t
  linarith only [t]

theorem no_stream (i j) : outflux h (row (present 1)) i j = 0 := by
  simp [outflux,row,present,prior,area,Complex.mul_im]

theorem indistinguishable :
    ∃ b, Budget.measure (earlier b) = Budget.measure (earlier (-b)) ∧
      (earlier b).c = (earlier (-b)).c ∧ (later b).c = (later (-b)).c ∧
      (later b).u = (later (-b)).u ∧
      extra (-b) < loading (present 1) R ∧ loading (present 1) R < extra b := by
  obtain ⟨a,c,d,e⟩ := same_record (360/361)
  exact ⟨360/361,a,c,d,e,by norm_num [load_ref,twin_energy]⟩

end Dent.WakeTest.Scale
