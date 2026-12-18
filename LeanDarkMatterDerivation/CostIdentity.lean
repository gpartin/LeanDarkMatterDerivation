/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CostScale

noncomputable section
namespace Dent.WakeTest.Budget
open Dent.Ring.Return
open Dent.Sheets hiding field
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G

open Dent.WakeTest.Memory
open Ring.Plane (share share_id)
open Inference.Region (ball enclosed gather)
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2


def expense (n : ℕ) :=
  ∑ i ∈ ball, (nativeEnergy (fields (field true n)) (fields (field true (n+1))) i -
     nativeEnergy (fields (field false n)) (fields (field false (n+1))) i)

variable {m : ℤ} {x y : Frame} {v w : Duo}

theorem amount_eq (a : Represents m x v) (b : Represents (denominator m) y w) (i) :
    (amountAt m x y i:ℝ) = (normalizer m:ℝ) * nativeEnergy (fields v) (fields w) i := by
  rw [transverse,amountAt,Int.cast_add,Int.cast_add,weighted_eq,pot_eq a]
  conv_rhs => rw [mul_add,Finset.mul_sum]
  congr 1
  · rw [Int.cast_mul,Int.cast_add,Int.cast_add,vel_eq (a.p i) (b.p i),
      vel_eq (a.u i) (b.u i),vel_eq (a.c i) (b.c i)]
    unfold normalizer;push_cast;ring
  · apply Finset.sum_congr rfl;intro j _
    rw [link_eq a];ring

theorem cost_eq (a : Represents m x v) (b : Represents (denominator m) y w) :
    (costN m x y:ℝ) =
      (normalizer m:ℝ) * ∑ i ∈ ball, nativeEnergy (fields v) (fields w) i := by
  rw [costN,region_eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => amount_eq a b i

variable {n : ℕ} {X Y' : Bool → Frame}

theorem total (a : ∀ s, Represents m (X s) (field s n))
    (b : ∀ s, Represents (denominator m) (Y' s) (field s (n+1))) :
    (price m X Y':ℝ) = (normalizer m:ℝ) * expense n := by
  rw [price,Int.cast_sub,cost_eq (a true) (b true),cost_eq (a false) (b false),
    expense,Finset.sum_sub_distrib,mul_sub]

attribute [local irreducible] expense price field
set_option maxHeartbeats 1000000 in
theorem price_interval {l u : ℤ} (mp : 0 < m)
    (a : ∀ s, Represents m (X s) (field s n))
    (b : ∀ s, Represents (denominator m) (Y' s) (field s (n+1)))
    (t : l * normalizer m < 100*price m X Y' ∧ 100*price m X Y' < u * normalizer m) :
    (l:ℝ)/100 < expense n ∧ expense n < (u:ℝ)/100 := by
  have p : (0:ℝ) < normalizer m := by unfold normalizer denominator;positivity
  have h₁ : (l:ℝ) * normalizer m < 100*(price m X Y':ℝ) := by exact_mod_cast t.1
  have h₂ : 100*(price m X Y':ℝ) < (u:ℝ) * normalizer m := by exact_mod_cast t.2
  rw [total a b] at h₁ h₂
  constructor <;> apply (mul_lt_mul_iff_right₀ p).mp <;> linarith only [h₁,h₂]

end Dent.WakeTest.Budget
