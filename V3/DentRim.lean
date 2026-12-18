import DentTransit
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

variable {s : Background} (law : Stage1.FreelyEvolves Wave.tick (base s))
include law


theorem equalHigh (p : ℤ) (a : Probe) (m : ℕ) (i : CubicSite) (hi : leadPlane p m ≤ depth i) :
    Carrier.amp (runAt s p a) (m+1) i = Carrier.amp (runAt s p a) (m+1) (flip i) := by
  have u : leadPlane p m ≤ depth (flip i) := hi
  rw [(crossed law p a m i hi).1,(crossed law p a m _ u).1,pairFlip]

theorem equalRim (p : ℤ) (a : Probe) (m : ℕ) (i : CubicSite) (hi : leadPlane p m - 2 < depth i) :
    Carrier.amp (runAt s p a) (m+1) i = Carrier.amp (runAt s p a) (m+1) (flip i) := by
  induction m generalizing i with
  | zero => exact (pairFlip p a.amp i).symm
  | succ m ih =>
    have g : leadPlane p m < depth i := by unfold leadPlane at *; omega
    have f : leadPlane p m < depth (flip i) := g
    have w (j) (t : leadPlane p m < depth j) := transmit law p a m j t.le 0
      (by rw [blank t,Complex.ofReal_zero])
    rw [w i g,w _ f]
    have z := bondFlip _ i (equalHigh law p a m i g.le)
    have eq := Finset.sum_eq_zero (s := (Finset.univ : Finset C19Neighbor))
      (f := fun e => (c19Weight e:ℂ) * (Carrier.amp (runAt s p a) (m+1) (nb i e) -
        Carrier.amp (runAt s p a) (m+1) (flip (nb i e)))) (by
        intro e _; rw [ih _ (by rw [stepDepth]; have := bounds e; omega),sub_self,mul_zero])
    rw [sub_eq_zero.mp (z.trans eq)]
    simp

def point (j : ℤ) : CubicSite := ![0,j,j]

omit law in
theorem prior (j : ℤ) : back (point j) = point (j-1) := by
  funext k; fin_cases k <;> norm_num [back,point,nb,infiniteGeometry,c19Coord] <;> ring

def diff (s : Background) (p : ℤ) (a : Probe) (m : ℕ) :=
  let x := Carrier.amp (runAt s p a) (m+2)
  let i := point (p+m)
  x i - x (flip i)

def contrast (s : Background) (p : ℤ) (a : Probe) (m : ℕ) :=
  let i := point (p+m)
  index (s (m+1)) i (size a m) - index (s (m+1)) (flip i) (size a m)

theorem lateralStep (p : ℤ) (a : Probe) (m : ℕ) :
    diff s p a m = ((Wave.tick^2 * size a m * contrast s p a m:ℝ):ℂ) +
      (stepRatio:ℂ)*(Carrier.amp (runAt s p a) (m+1) (back (point (p+m))) -
        Carrier.amp (runAt s p a) (m+1) (flip (back (point (p+m))))) := by
  let i := point (p+m)
  have hi : leadPlane p m = depth i := by simp [leadPlane,depth,i,point]; ring
  have hj : leadPlane p m = depth (flip i) := hi
  have b := bondFlip _ i (equalHigh law p a m i hi.le)
  rw [Finset.sum_eq_single 14] at b
  · unfold diff contrast
    dsimp only
    rw [transmit law p a m i hi.le (size a m) (by simp [i,point,pair]),
      transmit law p a m (flip i) hj.le (size a m) (by simp [i,point,flip,pair])]
    norm_num [c19Weight] at b
    rw [sub_eq_iff_eq_add.mp b]
    norm_num [i,stepRatio,back,show Wave.tick = 1/19 by rfl]
    ring
  · intro e _ h
    rw [equalRim law p a m _ (by rw [stepDepth]; have := (bounds e).2.2 h; omega),sub_self,mul_zero]
  · simp

end Delay
end DentOptics
