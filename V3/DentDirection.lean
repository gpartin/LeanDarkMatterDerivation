import DentControl
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

open Filter Topology

theorem firstFloor (a : Probe) (h : baseDrop a < depthDrop) :
    0 < ∑' k, incrementAt a k := by
  have m : Monotone (memory a) := monotone_nat_of_le_succ fun n => by
    rw [memoryStep]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (rateLt a _ _ h (by norm_num [depthDrop]) _).le))
  exact lt_of_lt_of_le (keepsSign a h 0)
    (ge_of_tendsto (memoryLimit a) (Eventually.of_forall fun n => m (Nat.zero_le n)))

theorem readingFades (a : Probe) (D : Patch) (hd : wide D) :
    Tendsto (readingAt D (actual a)) atTop (𝓝 0) := by
  have m := ((fade.mul_const a.amp).pow 2).mul (memoryLimit a)
  simpa only [show readingAt D (actual a) = _ from funext (actualReading a D hd),
    zero_mul,zero_pow (by decide : 2 ≠ 0)] using m

theorem relativeLimit (a : Probe) (D : Patch) (hd : wide D) :
    Tendsto (fun n => readingAt D (actual a) n / (attenuation n*a.amp)^2)
      atTop (𝓝 (∑' k, incrementAt a k)) := by
  refine (memoryLimit a).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [actualReading _ _ hd]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 (mul_ne_zero (rangeWeight n).1.ne' a.lit))).symm

@[irreducible] def Forward (q : History) (n : ℕ) : Prop :=
  0 < bracket (Carrier.amp q (n+2)) (Carrier.amp q (n+3)) (nose O n) 17

theorem moving {a : Probe} {d : ℝ} {q : History} (s : Passage a d q) (n : ℕ) :
    Forward q n := by
  unfold Forward
  exact forwardLink s n

def Persistent (a : Probe) (D : Patch) : Prop :=
    CrossingResult a D ∧
    (∀ n, readingAt D (comparison a) n = 0 ∧
      0 < readingAt D (actual a) n ∧
      Forward (actual a) n) ∧
    Tendsto (readingAt D (actual a)) atTop (𝓝 0) ∧
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => readingAt D (actual a) n / (attenuation n*a.amp)^2)
      atTop (𝓝 L)

theorem persistentOfDrop (a : Probe) (D : Patch) (hd : wide D)
    (h : baseDrop a < depthDrop) (w : CrossingResult a D) : Persistent a D := by
  refine ⟨w, ?_, readingFades a D hd, ∑' k, incrementAt a k, firstFloor a h, relativeLimit a D hd⟩
  intro n
  refine And.intro (neutralControl a D hd n) (And.intro ?_ ?_)
  case refine_2 => exact moving (actualPass a) n
  rw [actualReading a D hd]
  exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero (rangeWeight n).1.ne' a.lit)) (keepsSign a h n)

/-- Every finite distance for the same launch and the same crossing. -/
theorem persistenceBand : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ D, wide D → Persistent (sampleProbe e) D := by
  filter_upwards [weakBand,examples] with e w h
  exact fun D hd => persistentOfDrop (sampleProbe e) D hd h.1 (w D hd)

/-- Reversal is also carried to every depth. -/
theorem brightPersists (e : ℝ) (D : Patch) (hd : wide D) (n : ℕ) :
    readingAt D (actual (bright e)) n < 0 := by
  have h : depthDrop < baseDrop (bright e) := by
    change 409/6859 < 19 - Real.sqrt 357
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 357 by norm_num)]
  rw [actualReading _ D hd]
  apply mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (mul_ne_zero (rangeWeight n).1.ne' (bright e).lit))
  apply oppositeSign _ h _ n
  change 19 - Real.sqrt 357 < 19
  linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 357)]

end DentOptics
