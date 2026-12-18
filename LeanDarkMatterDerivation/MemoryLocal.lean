/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.MemoryChecks

noncomputable section
namespace Dent.WakeTest.Memory
open Dent.Ring.Return Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G


set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem repeat_sign : 0 < ((AP true R).bar.mul (AP true O)).y := by decide +kernel
theorem blank_carrier : P3 false O = zero := by decide +kernel

attribute [local irreducible] field Z Y C U P P3 C3n whole kept remainder d e f

/-- At the rebound the same face transports phase charge outwards again. -/
theorem renewed : 0 < outflux h (row (field true 3)) O 0 := by
  have a (i) : (AP true i).val = (e:ℂ)^2*area (row (Z true)) i := by
    rw [← Int.cast_pow];exact area_enc (c3 true) (p3 true) i
  have t : (0:ℝ) < (((AP true R).bar.mul (AP true O)).val).im := by
    change (0:ℝ) < (((AP true R).bar.mul (AP true O)).y:ℝ)
    exact_mod_cast repeat_sign
  rw [times,barred,a,a,imag_scaled] at t
  have p : (0:ℝ) < e := by exact_mod_cast ep
  have v := (mul_pos_iff_of_pos_left (pow_pos p 4)).mp t
  rw [third,outflux,show nb O 0 = R by rfl,show c19Weight 0 = 2 by rfl]
  exact mul_pos (by unfold h;norm_num) v

theorem no_control_return : remainder false = (field false 4).c O := by
  have a := p3 false O
  rw [blank_carrier,show zero.val = 0 by rfl] at a
  have p : (e:ℂ) ≠ 0 := by exact_mod_cast ep.ne'
  have z := (mul_eq_zero.mp a.symm).resolve_left p
  rw [remainder,carrier,third,z]; simp [wt]

theorem depth2 (i) (k : box d (C false i) (C true i) 580 610) :
    580/10000 < gap 2 i ∧ gap 2 i < 610/10000 := by
  rw [gap,second,second]
  have a := extract dp (c2 false i) (c2 true i) k
  norm_num at a ⊢
  exact a

theorem depth3 (i) {a b : ℤ} (k : box e (C3n false i) (C3n true i) a b) :
    (a:ℝ)/10000 < gap 3 i ∧ gap 3 i < (b:ℝ)/10000 := by
  rw [gap,third,third]
  exact extract ep (c3 false i) (c3 true i) k

def saved := ‖(field false 4).c O‖ - ‖remainder true‖

theorem survives :
    0 < gap 2 O ∧ gap 2 O < gap 3 O ∧ gap 3 O < saved ∧
    saved < gap 4 O ∧ 125/1000 < saved ∧ 190/1000 < gap 4 O ∧
    gap 4 O < 230/1000 := by
  have b := depth2 O early.1
  have c := depth3 O early.2.2.1
  have t := extract f_pos (whole_ok false) (whole_ok true) post
  have u := extract f_pos (kept_ok false) (kept_ok true) stripped
  rw [no_control_return] at u
  change _ < gap 4 O ∧ gap 4 O < _ at t
  change _ < saved ∧ saved < _ at u
  norm_num at c t u
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end Dent.WakeTest.Memory
