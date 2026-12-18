import CenterOptics
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

namespace Center
open Dent Dent.Late Filter Topology

theorem focusSplitContinuous (p : ℤ) (n : ℕ) : Continuous (focusSplitAt p n) :=
  (focusContinuousAtSite _ _ _).sub (focusContinuousAtSite _ _ _)

theorem focusRunningContinuous (p : ℤ) (n : ℕ) : Continuous (focusRunning p n) :=
  continuous_finsetSum _ fun i _ => focusSplitContinuous p i

theorem focusPathFree (t : ℝ) : Stage1.FreelyEvolves Wave.tick (base (track t)) :=
  newnative_path t

theorem focusRescaled (p : ℤ) (t e : ℝ) (m : ℕ) :
    contrast (track t) p (sampleProbe e) m = t^2 * focusSplitAt p m t := by
  simp only [contrast,unitSize,focusScaledIndex,focusSplitAt,focusValue]
  ring

theorem focusRecorded (t e : ℝ) (p : ℤ) (m : ℕ) :
    read (track t) p (sampleProbe e) m =
      Wave.tick^2 * (attenuation m)^2 * t^2 * focusRunning p m t := by
  rw [observed (focusPathFree t),unitSize]
  simp only [total,focusRescaled,← Finset.mul_sum,focusRunning]
  ring

theorem focusInnovation (t e : ℝ) (m : ℕ) (h : 0 < m) :
    added (track t) e m =
      Wave.tick^2 * (attenuation m)^2 * t^2 * focusSplitAt (-(m:ℤ)) m t := by
  cases m with
  | zero => omega
  | succ k =>
    rw [added,atScreen,focusRecorded,focusRecorded,Nat.add_sub_cancel]
    have u (p) : focusRunning p (k+1) t = focusRunning p k t + focusSplitAt p (k+1) t :=
      Finset.sum_range_succ _ _
    rw [u,attenuation,attenuation,pow_succ]
    ring

theorem focusVisit (t e : ℝ) (m : ℕ) (hm : 0 < m) : Visit (track t) e m := by
  refine ⟨?_,incomingRay (focusPathFree t) _ _ _ hm,?_,reached (focusPathFree t) e m⟩
  · unfold trial; exact freeAt _ _ _
  · intro i hi n hn
    exact earlier (focusPathFree t) e m n hn i hi.ge


set_option maxHeartbeats 4500000

theorem inwardCodes :
    0 < focusAccumulated (-34) 34 ∧ 0 < focusAccumulated (-35) 35 ∧
    0 < focusAccumulated (-36) 36 ∧ 0 < focusSignedCode (-34) 34 ∧
    0 < focusSignedCode (-35) 35 ∧ 0 < focusSignedCode (-36) 36 := by
  decide +kernel

attribute [local irreducible] focusSignedCode focusAccumulated focusRunning focusSplitAt track

def both (s : Background) (m : ℕ) : Prop :=
  ∀ e : ℝ, 0 < atScreen s e m ∧ 0 < added s e m

theorem bothNear (m : ℕ) (lo : 0 < m) (hi : m ≤ 36)
    (a : 0 < focusAccumulated (-(m:ℤ)) m) (b : 0 < focusSignedCode (-(m:ℤ)) m) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → both (track t) m := by
  have x : 0 < focusRunning (-(m:ℤ)) m 0 := by
    apply pos_of_mul_pos_right _ (denomPos m).le
    rw [focusEncodeRun m m hi le_rfl]
    exact_mod_cast a
  have y : 0 < focusSplitAt (-(m:ℤ)) m 0 := by
    apply pos_of_mul_pos_right _ (denomPos m).le
    rw [focusEncodeSplit m m hi le_rfl]
    exact_mod_cast b
  filter_upwards [opens (focusRunningContinuous _ _) x,
    opens (focusSplitContinuous _ _) y] with t u v ht e
  rw [atScreen,focusRecorded,focusInnovation _ _ _ lo]
  exact ⟨mul_pos (weightPos t ht m) u,mul_pos (weightPos t ht m) v⟩

theorem readings :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → both (track t) 34 ∧ both (track t) 35 ∧ both (track t) 36 := by
  obtain ⟨a,b,c,d,e,f⟩ := inwardCodes
  filter_upwards [bothNear 34 (by decide) (by decide) a d,
    bothNear 35 (by decide) (by decide) b e, bothNear 36 (by decide) le_rfl c f]
    with t u v w ht
  exact ⟨u ht,v ht,w ht⟩

end Center
end Delay
end DentOptics
