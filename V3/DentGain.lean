import DentFront
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


theorem boundsRatio : 0 < stepRatio ∧ stepRatio < 1 := by norm_num [stepRatio]

theorem rangeWeight (n : ℕ) : 0 < attenuation n ∧ attenuation n ≤ 1 :=
  ⟨pow_pos boundsRatio.1 _,pow_le_one₀ boundsRatio.1.le boundsRatio.2.le⟩

def scaledRate (a : Probe) (d : ℝ) (n : ℕ) :=
  rate (attenuation n * a.amp) (attenuation n * d)

def incrementAt (a : Probe) (n : ℕ) :=
  Wave.tick^2 * (scaledRate a depthDrop n - scaledRate a (baseDrop a) n)

def memory (a : Probe) (n : ℕ) := ∑ k ∈ Finset.range (n+1), incrementAt a k

theorem memoryStep (a : Probe) (n : ℕ) :
    memory a (n+1) = memory a n + incrementAt a (n+1) := Finset.sum_range_succ _ _

theorem rateLt (a : Probe) (x y : ℝ) (h : x < y) (b : y < 19) (n : ℕ) :
    scaledRate a x n < scaledRate a y n := by
  unfold scaledRate rate
  apply neg_lt_neg
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply (show Odd 5 by decide).strictMono_pow
  have m := mul_lt_mul_of_pos_left h (rangeWeight n).1
  have l : attenuation n * y < 19 := by
    nlinarith [(rangeWeight n).2, mul_pos (rangeWeight n).1 (sub_pos.mpr b)]
  nlinarith [mul_pos (sub_pos.mpr m) (sub_pos.mpr l)]

theorem keepsSign (a : Probe) (h : baseDrop a < depthDrop) (n : ℕ) :
    0 < memory a n := by
  apply Finset.sum_pos _ (Finset.nonempty_range_iff.mpr (by omega))
  intro k _
  exact mul_pos (by rw [show Wave.tick = 1/19 by rfl]; norm_num)
    (sub_pos.mpr (rateLt a _ _ h (by norm_num [depthDrop]) k))

theorem oppositeSign (a : Probe) (h : depthDrop < baseDrop a) (b : baseDrop a < 19)
    (n : ℕ) : memory a n < 0 := by
  apply Finset.sum_neg _ (Finset.nonempty_range_iff.mpr (by omega))
  intro k _
  exact mul_neg_of_pos_of_neg (by rw [show Wave.tick = 1/19 by rfl]; norm_num)
    (sub_neg.mpr (rateLt a _ _ h b k))

end DentOptics
