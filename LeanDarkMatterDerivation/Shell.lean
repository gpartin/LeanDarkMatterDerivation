/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Boundary

noncomputable section
namespace Dent.Inference.Region
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter V37WeakSourceBalance
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology


def ball : Patch := insert O (Finset.univ.image (nb O))

theorem here : O ∈ ball := Finset.mem_insert_self _ _
theorem member (j) : nb O j ∈ ball :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _,rfl⟩)

theorem gather (g : Dent.Site → ℝ) :
    ∑ i ∈ ball, g i = g O + ∑ k, g (nb O k) := by
  have x : O ∉ Finset.univ.image (nb O) := by
    simp [Finset.mem_image,face0]
  rw [ball,Finset.sum_insert x,Finset.sum_image (Point.nb_unique O).injOn]

def units (j : C19Neighbor) : ℕ := if j.val < 6 then 2 else 1
def outside (j : C19Neighbor) : ℕ :=
  ∑ k : C19Neighbor, if nb (nb O j) k ∈ ball then 0 else units k

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem geometry : ∀ j, outside j = if j.val < 6 then 10 else 15 := by
  decide +kernel

theorem outward (j : C19Neighbor) :
    (∑ k : C19Neighbor, if nb (nb O j) k ∈ ball then (0:ℝ) else c19Weight k) =
      if j.val < 6 then 10 else 15 := by
  have u : ∀ i, c19Weight i = (units i : ℝ) := by
    intro i; simp [units,c19Weight]
  have e := congrArg (fun n : ℕ => (n : ℝ)) (geometry j)
  simp only [outside,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_ofNat] at e
  simpa only [u] using e

theorem emitted (d : Deficit) (off : ∀ i, i ∉ ball → d i = 0) :
    enclosed ball d = 2*D * ∑ j : C19Neighbor, (if j.val < 6 then 10 else 15 : ℝ) * d (nb O j) := by
  rw [boundary,gather]
  have k : crossing ball d O = 0 := by simp [crossing,member]
  rw [k,zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← outward j,Finset.sum_mul,crossing]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases g : nb (nb O j) l ∈ ball
  · simp [g]
  · simp [g,off _ g]

theorem before (q s) : enclosed ball (observed q s) = 0 := by
  rw [enclosed,gather]
  exact sum_zero q s

end Dent.Inference.Region
