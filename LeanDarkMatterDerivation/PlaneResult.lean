/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.PlaneScale
import LeanDarkMatterDerivation.PlaneNumbers

noncomputable section
namespace Dent.Ring.Plane
open Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


theorem both (g : Site → G) : total g = westPart g + eastPart g := by
  simp only [total,westPart,eastPart,seven,add_assoc]

/-- Combine disjoint integer certificates before comparing the real observable. -/
theorem whole {g : Site → G} {r v w : ℤ} {x : ℝ}
    (p : 0 < r) (a : confirms r (westPart g) v) (b : confirms r (eastPart g) w)
    (h : (scaleD r:ℝ)*x = (total g:ℝ)) :
    (v:ℝ) + w - 10 < x*10^26 ∧ x*10^26 < (v:ℝ) + w + 10 := by
  have lo : (v+w-10)*scaleD r < total g*10^26 := by
    rw [both]; unfold scaleD; unfold confirms at a b; linarith
  have hi : total g*10^26 < (v+w+10)*scaleD r := by
    rw [both]; unfold scaleD; unfold confirms at a b; linarith
  have lower : ((v:ℝ)+w-10)*(scaleD r:ℝ) < (total g:ℝ)*10^26 := by exact_mod_cast lo
  have upper : (total g:ℝ)*10^26 < ((v:ℝ)+w+10)*(scaleD r:ℝ) := by exact_mod_cast hi
  rw [← h] at lower upper
  constructor <;> apply (mul_lt_mul_iff_right₀ (positive p)).mp <;> linarith

attribute [local irreducible] axialFlow energy runRing plane e f scaleD B₃ B₄ total westPart eastPart

theorem e_pos : 0 < e := by unfold e d denominator; positivity

theorem spin3 :
    1513985100940910365 < plane (-I) 3 * 10^26 ∧ plane (-I) 3 * 10^26 < 1513985100940910385 := by
  have a := whole e_pos spin3W spin3E (plane_scaled (b3 spin spin_wt) (by decide))
  rw [spin_val] at a
  norm_num at a ⊢
  exact a

theorem one3 :
    1513985100944298467 < plane 1 3 * 10^26 ∧ plane 1 3 * 10^26 < 1513985100944298487 := by
  have a := whole e_pos one3W one3E (plane_scaled (b3 one one_wt) (by decide))
  rw [one_val] at a
  norm_num at a ⊢
  exact a

theorem spin4 :
    168850319358187443928 < plane (-I) 4 * 10^26 ∧ plane (-I) 4 * 10^26 < 168850319358187443948 := by
  have a := whole f_pos spin4W spin4E (plane_scaled (b4 spin spin_wt) (by decide))
  rw [spin_val] at a
  norm_num at a ⊢
  exact a

theorem one4 :
    168850319358536028841 < plane 1 4 * 10^26 ∧ plane 1 4 * 10^26 < 168850319358536028861 := by
  have a := whole f_pos one4W one4E (plane_scaled (b4 one one_wt) (by decide))
  rw [one_val] at a
  norm_num at a ⊢
  exact a

def excess (n : ℕ) := plane (-I) n - plane 1 n
def window (b : ℂ) := plane b 1 + plane b 2 + plane b 3 + plane b 4

theorem bounds :
    -339/10^22 < excess 3 ∧ excess 3 < -338/10^22 ∧
    -349/10^20 < excess 4 ∧ excess 4 < -348/10^20 := by
  unfold excess
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [spin3,one3,spin4,one4]

/-- Removing the central bond leaves a difference more negative than
the positive central excess. Includes every diagonal crossing. -/
theorem remainder :
    plane (-I) 4 - axialFlow 1 (-I) 4 - (plane 1 4 - axialFlow 1 1 4) <
      -(axialFlow 1 (-I) 4 - axialFlow 1 1 4) := by
  have p := bounds.2.2.2
  unfold excess at p
  linarith

set_option maxHeartbeats 1000000 in
theorem plane_test :
    (∀ i, energy 1 (-I) i = energy 1 1 i) ∧
    axialFlow 1 1 4 < axialFlow 1 (-I) 4 ∧
    0 < plane (-I) 3 ∧ plane (-I) 3 < plane 1 3 ∧
    0 < plane (-I) 4 ∧ plane (-I) 4 < plane 1 4 ∧
    0 < window (-I) ∧ window (-I) < window 1 ∧
    -353/10^20 < window (-I) - window 1 ∧ window (-I) - window 1 < -351/10^20 := by
  have a := early spin spin_wt
  have b := early one one_wt
  rw [spin_val] at a
  rw [one_val] at b
  unfold window
  rw [a.1,a.2,b.1,b.2]
  refine ⟨ring_test.2.2.1,Dent.Ring.Return.return_test.2.2.2.2.2.1,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [spin3,spin4,one3,one4]

end Dent.Ring.Plane
