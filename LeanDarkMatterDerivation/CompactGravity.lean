/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CompactReference

noncomputable section
namespace Dent.Compact
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 V37WeakSourceBalance
open scoped LeanEinstein.Stage2

def delta (k : ℕ) (i : Site) :=
  observedSheet (trial k travel 2) i - observedSheet (refRun k 2) i

def dropC : ℝ := 401/(19*361*χref)

theorem region (k : ℕ) (hk : 5 ≤ k) (i : Site) (hi : inside 2 i)
    (xi : i 0 = 0 ∨ i 0 = 1 ∨ i 0 = 2) :
    delta k i = if i 0 = 0 then dropC else 0 := by
  have a : (trial k travel 2).c i = second.c (i 0) :=
    (core k travel prior launch 2 (by omega) hi).2.2
  have b : (refRun k 2).c i = (lines prior blank 2).c (i 0) :=
    (core k standing prior blank 2 (by omega) hi).2.2
  have f : (lines prior blank 2).c 0 = 19 ∧ (lines prior blank 2).c 1 = outerC ∧
      (lines prior blank 2).c 2 = outerC := by
    norm_num [lines,update,prior,blank,launch,kickC,h,pair,plain,axial,
      wt,Complex.normSq_apply,outerC]
  obtain ⟨_,_,_,_,_,_,_,_,c,d,e,_⟩ := boundary_data
  simp only [delta,observedSheet,clock,V37CycleClockLoad.clock,V37CycleClockLoad.y,
    fields,a,b,den_c]
  rcases xi with x|x|x
  · rw [x,c,f.1]
    have t : innerC = ((19-401/(19*361):ℝ):ℂ) := by unfold innerC;push_cast;rfl
    rw [t,show (19:ℂ) = ((19:ℝ):ℂ) by norm_num]
    simp only [wt,Complex.normSq_ofReal,← pow_two]
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 19-401/(19*361)),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 19)]
    norm_num [dropC,V37Substrate.chi0]
  · norm_num [x,d,f.2.1]
  · norm_num [x,e,f.2.2]

/-- The neighboring probe sees the negative part of the signed source estimate. -/
theorem negative_reading (k : ℕ) (hk : 5 ≤ k) :
    Inference.decode (observedSheet (trial k travel 2)) R -
    Inference.decode (observedSheet (refRun k 2)) R = -(12*D*dropC) := by
  have lin : Inference.decode (observedSheet (trial k travel 2)) R -
      Inference.decode (observedSheet (refRun k 2)) R = Inference.decode (delta k) R := by
    unfold Inference.decode FlatClock.L radialLaplacian
    rw [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold delta
    ring
  have r : inside 1 R := outer (show inside 0 O from by intro a;simp [O]) 0
  have z : delta k R = 0 := by
    rw [region k hk R (inc r (by decide)) (.inr (.inl rfl)), show R 0 = 1 from rfl]
    norm_num
  have a (j : C19Neighbor) :
      delta k (nb R j) = if c19Coord 0 j = -1 then dropC else 0 := by
    have f : nb R j 0 = 1 + c19Coord 0 j := rfl
    have g : ∀ j, |c19Coord 0 j| ≤ 1 := by decide
    have s := abs_le.mp (g j)
    rw [region k hk _ (outer r j) (by omega),f]
    split_ifs <;> first | rfl | omega
  rw [lin]
  unfold Inference.decode FlatClock.L radialLaplacian
  simp only [← show nb = infiniteGeometry.neighbor from rfl,z,a]
  norm_num [Fin.sum_univ_succ,c19Coord,normalizedWeight,c19Weight]
  ring

end Dent.Compact
