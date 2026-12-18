import DentTransit
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

open Dent.Late

/-- Divided difference of the fifth power, including coincident inputs. -/
def polynomial (x y : ℝ) := x^4 + x^3*y + x^2*y^2 + x*y^3 + y^4

def coeffAt (n : ℕ) (i : CubicSite) (r t : ℝ) :=
  -Dent.wt ((mode n t).p i) +
    3/19^8 * Dent.Spatial.gain n i t * polynomial (r^2) (r^2-t^2*Dent.Spatial.gain n i t)

theorem scaledIndex (n : ℕ) (i : CubicSite) (r t : ℝ) :
    index (path t n) i r = -(3*(r^2)^5/19^8) + t^2 * coeffAt n i r t := by
  have z : Dent.wt ((path t n).p i) = t^2 * Dent.wt ((mode n t).p i) := by
    simp only [path,encode,wt_scale]
  rw [index,d_eq,z,coeffAt,polynomial]
  ring

theorem continuousAtSite (n : ℕ) (i : CubicSite) (r : ℝ) :
    Continuous (coeffAt n i r) := by
  have w := (ms n i).1
  have g := gain_cont n i
  unfold coeffAt polynomial
  fun_prop


def value (n : ℕ) (i : CubicSite) (t : ℝ) :=
  coeffAt (n+1) i (attenuation n) t

theorem atZero {n r : ℕ} {a : Col} (w : holds (mode (n+1) 0) (n+1) r a)
    (i : CubicSite) (h : inside r i) :
    value n i 0 =
    -((line a.u i:ℝ)^2 + (line a.v i:ℝ)^2) +
      15/19^8 * ((pairs a.f i:ℝ) / 361^(n+1)) * (2/361:ℝ)^(8*n) := by
  obtain ⟨u,v,z⟩ := w i h
  have e : Dent.Spatial.gain (n+1) i 0 = (pairs a.f i:ℝ) / 361^(n+1) := by
    apply (eq_div_iff (by positivity)).mpr
    simp only [Dent.Spatial.gain,delta,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
    linarith only [z]
  simp only [value,coeffAt,polynomial,e,Dent.wt,Complex.normSq_apply,u,v,
    attenuation,stepRatio,mul_comm 8 n,pow_mul]
  ring

end Delay
end DentOptics
