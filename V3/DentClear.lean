import DentRay
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

open Dent.Late

/-- Forward direction on the last diagonal bond. -/
def arrives (s : Background) (p : ℤ) (a : Probe) (m : ℕ) :=
  let q := runAt s p a
  let i := point (p+m)
  0 < bracket (Carrier.amp q m) (Carrier.amp q (m+1)) (back i) 17

theorem incomingRay {s : Background} (law : Stage1.FreelyEvolves Wave.tick (base s))
    (p : ℤ) (a : Probe) (m : ℕ) (h : 0 < m) : arrives s p a m := by
  cases m with
  | zero => omega
  | succ m =>
    let i := point (p + ((m+1:ℕ):ℤ))
    have h : leadPlane p (m+1) = depth i := by simp [leadPlane,depth,i,point]; ring
    have j : back i = point (p+m) := by unfold i; rw [prior,show p+((m+1:ℕ):ℤ)-1 = p+m by omega]
    have q := crossed law p a (m+1) i h.le
    have u := crossed law p a m (point (p+m)) (by simp [leadPlane,depth,point]; omega)
    unfold arrives
    dsimp only
    rw [bracket,show nb (back i) 17 = i from wind i,q.1,q.2,j,u.1]
    simp [i,point,pair,dotR,Complex.mul_re,size]
    nlinarith [mul_pos (mul_pos (rangeWeight m).1 (rangeWeight (m+1)).1)
      (sq_pos_of_ne_zero a.lit)]

/-- Increment after subtracting the incoming face reading on that same launch. -/
def turn (s : Background) (p : ℤ) (a : Probe) (m : ℕ) :=
  read s p a (m+1) - stepRatio^2 * read s p a m

theorem turnLaw {s : Background} (law : Stage1.FreelyEvolves Wave.tick (base s))
    (p : ℤ) (a : Probe) (m : ℕ) :
    turn s p a m = Wave.tick^2 * (size a (m+1))^2 * contrast s p a (m+1) := by
  have u : total s p a (m+1) = total s p a m + contrast s p a (m+1) :=
    Finset.sum_range_succ _ _
  rw [turn,observed law,observed law,u]
  unfold size attenuation
  rw [pow_succ]
  ring

theorem clearedIff {s : Background} (law : Stage1.FreelyEvolves Wave.tick (base s))
    (p : ℤ) (a : Probe) (m : ℕ)
    (x : (s (m+2)).p (point (p+((m+1:ℕ):ℤ))) = 0)
    (y : (s (m+2)).p (flip (point (p+((m+1:ℕ):ℤ)))) = 0) :
    0 < turn s p a m ↔
    deficit (s (m+2)) (flip (point (p+((m+1:ℕ):ℤ)))) <
    deficit (s (m+2)) (point (p+((m+1:ℕ):ℤ))) := by
  have pos : 0 < Wave.tick^2 * (size a (m+1))^2 := by
    exact mul_pos (by rw [show Wave.tick = 1/19 by rfl];norm_num)
      (sq_pos_of_ne_zero (mul_ne_zero (rangeWeight _).1.ne' a.lit))
  rw [turnLaw law,mul_pos_iff_of_pos_left pos]
  simp only [contrast,index,x,y,Dent.wt,map_zero,zero_add,sub_pos,neg_lt_neg_iff,
    div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 19^8),
    mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<3),
    (show Odd 5 by decide).strictMono_pow.lt_iff_lt,sub_lt_sub_iff_left]

end Delay
end DentOptics
