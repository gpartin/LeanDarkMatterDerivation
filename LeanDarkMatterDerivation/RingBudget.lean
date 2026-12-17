/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingResponse

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open LeanEinstein.Stage2 (nativeEnergy)
open Dent.Inference.Region (ball gather)

def costAt (a b : ℂ) (i : Site) :=
  nativeEnergy (fields (startRing a b)) (fields (second a b)) i
def cost (a b : ℂ) := ∑ i ∈ ball, (costAt a b i - costAt 0 0 i)

theorem mask_nb : ∀ j : C19Neighbor, M (nb O j) = if j.val < 4 then 1 else 0 := by decide +kernel

theorem four : ∑ i ∈ ball, (M i : ℝ) = 4 := by
  rw [gather,show M O = 0 by decide]
  simp only [mask_nb,Fin.sum_univ_succ]
  norm_num

theorem bond (j : C19Neighbor) (p q u v : ℂ) :
    Stage1.bond j (xy p u) (cz 19) (xy q v) (cz 19) -
    Stage1.bond j (xy 0 u) (cz 19) (xy 0 v) (cz 19) =
    c19Weight j / 2 * wt (p-q) := by
  norm_num [Stage1.bond,V37Substrate.chi0,xy,cz,wedge,difference,density,Fin.sum_univ_succ,
    wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem local_cost (i : Site) (a b : ℂ) (ha : wt a = 1) (hb : wt b = 1) :
    361/2 * (M i:ℝ) ≤
      Stage1.onsite (xy (carrier a b i) (sensor i)) (cz 19) -
      Stage1.onsite (xy 0 (sensor i)) (cz 19) := by
  by_cases e : onRing i
  · obtain ⟨v,_,w,_⟩ := ring_data a b 1 ha hb i e
    norm_num [Stage1.onsite,den_xy,w,(empty _ (distinct e)).1,v,
      show wt 0 = 0 by simp [wt], show wt 19 = 361 by norm_num [wt,Complex.normSq_apply],
      V37Substrate.radialWell,V37Substrate.chi0]
  · rw [uncovered _ e,absent _ _ _ e];simp

theorem per_site (a b : ℂ) (ha : wt a = 1) (hb : wt b = 1) (i : Site) :
    361/2 * (M i:ℝ) ≤ costAt a b i - costAt 0 0 i := by
  have z (j) : carrier 0 0 j = 0 := by simp [carrier]
  have z0 : wt 0 = 0 := by simp [wt]
  have p : (second 0 0).p i = 0 := by
    rw [(expansions _ _ _).1,show carrier 0 0 = fun _ => 0 from funext z]
    simp [lap,scalarC19Laplacian]
  have e := response a b 1 ha hb i
  have f := response 0 0 0 z0 z0 i
  have dif (x y z w : ℂ) : density (difference (xy x y) (xy z w)) = wt (z-x)+wt (w-y) := by
    simp [density,difference,xy,wt,Fin.sum_univ_succ]
  simp only [costAt,nativeEnergy,fields,startRing,z,p,dif,sub_zero,z0,e.1,f.1]
  rw [add_sub_add_comm,add_sub_add_comm,← Finset.sum_sub_distrib]
  apply le_add_of_le_of_nonneg
  · refine le_add_of_nonneg_of_le ?_ (local_cost i a b ha hb)
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have v : 0 ≤ wt ((second a b).p i - carrier a b i) := Complex.normSq_nonneg _
    apply add_le_add (add_le_add_left v _)
    by_cases r : onRing i
    · have g : (second 0 0).c i = 19 := by
        rw [f.2];simp [C,dent,(empty _ (distinct r)).1]
      rw [g]
      have q (x : ℂ) : density (difference (cz 19) (cz x)) = wt (x-19) := by
        simp [density,difference,cz,Fin.sum_univ_succ,wt]
      rw [q,q,sub_self,z0];exact Complex.normSq_nonneg _
    · rw [e.2,f.2]; simp [C,uncovered _ r]
  · apply Finset.sum_nonneg
    intro j _
    rw [bond]
    exact mul_nonneg (div_nonneg (weight_pos j).le (by norm_num)) (Complex.normSq_nonneg _)

set_option maxHeartbeats 1200000 in
theorem accounting (a b : ℂ) (ha : wt a = 1) (hb : wt b = 1) :
    722 ≤ cost a b := by
  have e := Finset.sum_le_sum (s := ball) (fun i _ => per_site a b ha hb i)
  rw [← Finset.mul_sum,four] at e
  rw [show (361:ℝ)/2 * 4 = 722 by norm_num] at e
  unfold cost
  exact e

end Dent.Ring
