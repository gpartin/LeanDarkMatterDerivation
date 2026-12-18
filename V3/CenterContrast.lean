import CenterRead
import CenterTransfer
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

namespace Center
open Dent Dent.Late Filter Topology

/-- These are the two additive terms in the unchanged local contrast.
No field is frozen or removed to perform this decomposition. -/
def direct (x : Slice) := wt (x.p (flip (point 0))) - wt (x.p (point 0))
def axial (x : Slice) (r : ℝ) :=
  3 * ((r^2 - deficit x (flip (point 0)))^5 - (r^2 - deficit x (point 0))^5) / 19^8

theorem components (s : Background) (m : ℕ) (e : ℝ) :
    contrast s (-(m:ℤ)) (sampleProbe e) m =
      direct (s (m+1)) + axial (s (m+1)) (attenuation m) := by
  simp only [contrast,index,neg_add_cancel,unitSize,direct,axial]
  ring

theorem decomposed {s : Background} (law : Stage1.FreelyEvolves Wave.tick (base s))
    (m : ℕ) (hm : 0 < m) (e : ℝ) :
    added s e m = Wave.tick^2 * (attenuation m)^2 *
      (direct (s (m+1)) + axial (s (m+1)) (attenuation m)) := by
  cases m with
  | zero => omega
  | succ k =>
    rw [added,atScreen,Nat.add_sub_cancel,← components s _ e,← unitSize e (k+1)]
    exact turnLaw law _ _ k

theorem directScale (n : ℕ) (t : ℝ) :
    direct (track t n) = t^2 * direct (series n t) := by
  simp only [direct,track,encode,wt_scale,mul_sub]

theorem directCont (n : ℕ) : Continuous (fun t => direct (series n t)) :=
  (cont_wt.comp (newms n _).1).sub (cont_wt.comp (newms n _).1)

def dominant (s : Background) (m : ℕ) :=
  |direct (s (m+1))| < axial (s (m+1)) (attenuation m)

attribute [local irreducible] track series focusSignedCode focusSplitAt

theorem dominates (m : ℕ) (hi : m ≤ 36) (a : 0 < focusSignedCode (-(m:ℤ)) m)
    (silentHere : ∀ i, inside 1 i → (series (m+1) 0).p i = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → dominant (track t) m := by
  have z : direct (series (m+1) 0) = 0 := by
    have i : inside 1 (point 0) := by intro k; fin_cases k <;> simp [point]
    have j : inside 1 (flip (point 0)) := by intro k; fin_cases k <;> simp [point,flip]
    rw [direct,silentHere _ i,silentHere _ j,sub_self]
  have y : 0 < focusSplitAt (-(m:ℤ)) m 0 := by
    apply pos_of_mul_pos_right _ (denomPos m).le
    rw [focusEncodeSplit m m hi le_rfl]
    exact_mod_cast a
  have l : |direct (series (m+1) 0)| + direct (series (m+1) 0) < focusSplitAt (-(m:ℤ)) m 0 :=
    by simpa only [z,abs_zero,add_zero] using y
  filter_upwards [rising ((directCont (m+1)).abs.add (directCont (m+1)))
    (focusSplitContinuous _ _) l] with t h ht
  have u := focusRescaled (-(m:ℤ)) t 0 m
  rw [components,directScale] at u
  simp only [Pi.add_apply] at h
  have v := mul_lt_mul_of_pos_left h (sq_pos_of_pos ht)
  rw [← u,mul_add] at v
  rw [dominant,directScale,abs_mul,abs_of_nonneg (sq_nonneg t)]
  linarith only [v]

theorem control :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
      dominant (track t) 34 ∧ dominant (track t) 35 ∧ dominant (track t) 36 := by
  obtain ⟨_,_,_,a,b,c⟩ := inwardCodes
  filter_upwards [dominates 34 (by decide) a (fun _ hi => (quietLayers hi).2.1),
    dominates 35 (by decide) b (fun _ hi => (quietLayers hi).2.2.1),
    dominates 36 le_rfl c (fun _ hi => (quietLayers hi).2.2.2)] with t x y z ht
  exact ⟨x ht,y ht,z ht⟩

end Center
end Delay
end DentOptics
