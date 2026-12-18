/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.WakeBalance

noncomputable section
namespace Dent.WakeTest
open Dent.Ring.Return
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


open Dent.Compact (mem_box)

/-- V1 source charge departs. The additional real term parallel to the
carrier in its previous layer has zero imaginary pairing with it. -/
theorem departure (same : Bool) (i : Site) :
    charge (row (initial true same)) (row (prior true)) i = (if i = O then 4/361 else 0) ∧
    charge (row (prior true)) (row (sample true true same)) i = (if i = R then 4/361 else 0) := by
  refine ⟨?_,after_charge 0 i⟩
  rw [← before_charge 0 i]
  change (star ((launch 0).p i - (h:ℂ)^2 * (wt (oldU i):ℂ) * wave i) * wave i).im =
    (star ((launch 0).p i)*wave i).im
  rw [star_sub,sub_mul,Complex.sub_im]
  have a (r : ℝ) (z : ℂ) : (star ((r:ℂ)*z)*z).im = 0 := by
    simp [Complex.mul_im,Complex.mul_re];ring
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,a,sub_zero]

theorem one_inside (s l k : Bool) : amount (prior s) (sample s l k) = 1 := by
  have z : O ∈ half := Finset.mem_filter.mpr
    ⟨(mem_box 1 O).mpr (by unfold Late.inside;decide),by decide⟩
  rw [amount,Finset.sum_eq_single_of_mem O z]
  · cases k <;> norm_num [count,charge,probe,prior,sample,sense,oldU,pad,Complex.mul_im,
      Complex.div_re,Complex.normSq_apply]
  · intro i m g
    have b : i ≠ W := by
      have a := (Finset.mem_filter.mp m).2
      intro w; rw [w] at a; exact (by decide : ¬ 0 ≤ W 0) a
    simp [count,charge,probe,prior,oldU,pad,g,b]

def reading (s l k : Bool) :=
  amount (next s l k) (tick (sample s l k) (next s l k))

theorem ledger (s l k : Bool) :
    reading s l k - 1 = cutFlow (sample s l k) + cutFlow (next s l k) := by
  have a := gain (prior s) (sample s l k) (small s l k) (held_now s l k)
  rw [one_inside] at a
  have b := gain (sample s l k) (next s l k) (small_next s l k) (held_next s l k)
  change amount (sample s l k) (next s l k) - 1 = _ at a
  change reading s l k - amount (sample s l k) (next s l k) = _ at b
  linarith only [a,b]

theorem dented (l : Bool) :
    0 < wt (medium true l O) ∧ wt (medium true l O) < wt (medium true l W) ∧
    medium true l W = medium false l W := by
  have z : (released 0).c W = 19 := (release_other 0 1 (by decide)).2
  cases l <;> norm_num [medium,dent_O,z,dent,pad,wt,Complex.normSq_apply,
    Complex.div_re,Complex.div_im]

end Dent.WakeTest
