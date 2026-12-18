import DentRay
import DentSigns
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial


def atScreen (s : Background) (e : ℝ) (m : ℕ) :=
  read s (-(m:ℤ)) (sampleProbe e) m

/-- The incoming reading is on the preceding face, measured on the same ray. -/
def added (s : Background) (e : ℝ) (m : ℕ) :=
  atScreen s e m - stepRatio^2 * read s (-(m:ℤ)) (sampleProbe e) (m-1)

theorem pathFree (t : ℝ) : Stage1.FreelyEvolves Wave.tick (base (path t)) :=
  native_path t

theorem unitSize (e : ℝ) (m : ℕ) : size (sampleProbe e) m = attenuation m :=
  mul_one _

theorem rescaled (p : ℤ) (t e : ℝ) (m : ℕ) :
    contrast (path t) p (sampleProbe e) m = t^2 * splitAt p m t := by
  simp only [contrast,unitSize,scaledIndex,splitAt,value]
  ring

theorem recorded (t e : ℝ) (p : ℤ) (m : ℕ) :
    read (path t) p (sampleProbe e) m =
      Wave.tick^2 * (attenuation m)^2 * t^2 * running p m t := by
  rw [observed (pathFree t),unitSize]
  simp only [total,rescaled,← Finset.mul_sum,running]
  ring

theorem innovation (t e : ℝ) (m : ℕ) (h : 0 < m) :
    added (path t) e m =
      Wave.tick^2 * (attenuation m)^2 * t^2 * splitAt (-(m:ℤ)) m t := by
  cases m with
  | zero => omega
  | succ k =>
    rw [added,atScreen,recorded,recorded,Nat.add_sub_cancel]
    have u (p) : running p (k+1) t = running p k t + splitAt p (k+1) t :=
      Finset.sum_range_succ _ _
    rw [u,attenuation,attenuation,pow_succ]
    ring

theorem weightPos (t : ℝ) (h : 0 < t) (m : ℕ) :
    0 < Wave.tick^2 * (attenuation m)^2 * t^2 := by
  have z : 0 < Wave.tick := by rw [show Wave.tick = 1/19 by rfl]; norm_num
  have := (rangeWeight m).1
  positivity

def outcomes (s : Background) (e : ℝ) : Prop :=
  atScreen s e 5 < 0 ∧ atScreen s e 6 < 0 ∧ 0 < atScreen s e 7 ∧
  added s e 5 < 0 ∧ added s e 6 < 0 ∧ added s e 7 < 0

attribute [local irreducible] read running splitAt path

theorem observations (t e : ℝ) (ht : 0 < t) (p : pattern t) : outcomes (path t) e := by
  have negMul {x y : ℝ} (h : 0 < x) : x * y < 0 ↔ y < 0 := by
    exact ⟨fun j => neg_of_mul_neg_right j h.le, fun j => mul_neg_of_pos_of_neg h j⟩
  have neg (m : ℕ) : atScreen (path t) e m < 0 ↔ running (-(m:ℤ)) m t < 0 := by
    rw [atScreen,recorded,negMul (weightPos t ht m)]
  have pos (m : ℕ) : 0 < atScreen (path t) e m ↔ 0 < running (-(m:ℤ)) m t := by
    rw [atScreen,recorded,mul_pos_iff_of_pos_left (weightPos t ht m)]
  have last (m : ℕ) (hm : 0 < m) :
      added (path t) e m < 0 ↔ splitAt (-(m:ℤ)) m t < 0 := by
    rw [innovation _ _ _ hm,negMul (weightPos t ht m)]
  rw [outcomes,neg,neg,pos,last 5 (by decide),last 6 (by decide),last 7 (by decide)]
  exact p

end Delay
end DentOptics
