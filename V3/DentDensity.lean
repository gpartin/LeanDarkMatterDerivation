import DentPairField
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


theorem delayedDensity (a : Probe) (d : ℝ) :
    density ((train a d 3).chi O) = (lateral a d)^2 + (delayedAmp a)^2 + (axial a d)^2 := by
  rw [centreTrain]
  simp [density,Fin.sum_univ_succ,Complex.normSq_apply]
  ring

theorem lighter (e : ℝ) :
    let a := sampleProbe e
    density ((train a depthDrop 3).chi O) < density ((train a (baseDrop a) 3).chi O) := by
  let a := sampleProbe e
  change density ((train a depthDrop 3).chi O) < density ((train a (baseDrop a) 3).chi O)
  rw [delayedDensity,delayedDensity]
  have x : a.amp = 1 := rfl
  have b : 0 < baseDrop a ∧ baseDrop a < 3/100 := by
    change 0 < 19 - Real.sqrt 360 ∧ 19 - Real.sqrt 360 < 3/100
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 360),Real.sqrt_pos.mpr
      (by norm_num : (0:ℝ) < 360)]
  have k : 0 < rate a.amp depthDrop ∧ rate a.amp depthDrop < 1/1000 := by
    rw [x]; norm_num [rate,depthDrop]
  have v : 0 < lateral a depthDrop ∧ lateral a depthDrop < 19/10 := by
    unfold lateral; rw [x] at k ⊢; constructor <;> linarith
  have w : 18/10 < lateral a (baseDrop a) := by
    rw [lateral,atRadius,x]; norm_num
  have m : 0 < axial a depthDrop ∧ axial a depthDrop < 189/10 := by
    unfold axial; unfold depthDrop at *
    constructor <;> linarith
  have n : 1893/100 < axial a (baseDrop a) := by
    rw [axial,atRadius]; linarith
  nlinarith [mul_pos (sub_pos.mpr v.2) (add_pos v.1 (by norm_num : (0:ℝ)<19/10)),
    mul_pos (sub_pos.mpr m.2) (add_pos m.1 (by norm_num : (0:ℝ)<189/10))]

theorem wellLt {u v : C3} (h : density u < density v) : well v < well u := by
  unfold well
  apply neg_lt_neg
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact (show Odd 5 by decide).strictMono_pow (sub_lt_sub_right h _)

attribute [local irreducible] train

theorem deeper (e : ℝ) :
    let a := sampleProbe e
    well ((train a (baseDrop a) 3).chi O) < well ((train a depthDrop 3).chi O) := by
  let a := sampleProbe e
  exact @wellLt ((train a depthDrop 3).chi O) ((train a (baseDrop a) 3).chi O) (lighter e)

end DentOptics
