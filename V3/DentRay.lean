import DentRim
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

variable {s : Background} (law : Stage1.FreelyEvolves Wave.tick (base s))
include law


def total (s : Background) (p : ℤ) (a : Probe) (m : ℕ) :=
  ∑ k ∈ Finset.range (m+1), contrast s p a k

theorem sumLaw (p : ℤ) (a : Probe) (m : ℕ) :
    diff s p a m = ((Wave.tick^2 * size a m * total s p a m:ℝ):ℂ) := by
  induction m with
  | zero =>
    rw [lateralStep law]
    have h (i) : Carrier.amp (runAt s p a) (0+1) i = pair p a.amp i := rfl
    simp [h,pairFlip,total]
  | succ m ih =>
    rw [lateralStep law,prior,show p + ((m+1:ℕ):ℤ)-1 = p+m by omega]
    unfold diff at ih
    dsimp only at ih
    have step : total s p a (m+1) = total s p a m + contrast s p a (m+1) :=
      Finset.sum_range_succ _ _
    rw [ih,step]
    unfold size attenuation
    rw [pow_succ]
    push_cast
    ring

/-- Positive for transfer from x=1 toward x=0 across the central face. -/
def read (s : Background) (p : ℤ) (a : Probe) (m : ℕ) :=
  -bracket (Carrier.amp (runAt s p a) (m+1)) (Carrier.amp (runAt s p a) (m+2))
    (point (p+m)) 0

theorem observed (p : ℤ) (a : Probe) (m : ℕ) :
    read s p a m = Wave.tick^2 * (size a m)^2 * total s p a m := by
  let i := point (p+m)
  have hi : leadPlane p m = depth i := by simp [leadPlane,i,depth,point]; ring
  have hj : leadPlane p m = depth (flip i) := hi
  have right : nb i 0 = flip i := by
    funext k; fin_cases k <;> norm_num [nb,infiniteGeometry,c19Coord,flip,i,point]
  have u : Carrier.amp (runAt s p a) (m+1) i = (size a m:ℂ) := by
    rw [(crossed law p a m _ hi.le).1]; simp [pair,i,point]
  have g := sumLaw law p a m
  unfold diff at g
  dsimp only at g
  unfold read bracket
  rw [right,← equalHigh law p a m i hi.le,u,sub_eq_iff_eq_add.mp g]
  simp [dotR,Complex.mul_re,i,pow_two]
  ring

end Delay
end DentOptics
