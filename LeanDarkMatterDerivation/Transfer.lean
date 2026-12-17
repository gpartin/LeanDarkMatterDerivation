/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Interface

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


def flux (f : Profile) (x : ℤ) :=
  (6*h^2*(2/361)) * (star (f (x+1))*f x).im

theorem cut (s : Slice) (f : Profile) (eq : area s = flat f) (i : Site) :
    ∑ j, outflux h s i j = flux f (i 0) - flux f (i 0 + -1) := by
  have l : (star (area s i) * lap (area s) i).im =
      ∑ j, c19Weight j * (star (area s (nb i j))*area s i).im := by
    rw [mean_lap,mul_sub,Finset.mul_sum,Complex.sub_im,Complex.im_sum]
    have z : (star (area s i)*(24*area s i)).im = 0 := by
      simp [Complex.mul_im,Complex.mul_re];ring
    rw [z,zero_sub,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.mul_re,Complex.mul_im]
    ring
  simp only [outflux,mul_assoc,← Finset.mul_sum,← l]
  rw [eq,flat_lap]
  simp [flat,flux,Complex.mul_im,Complex.mul_re]
  ring

variable (d : ProfileData) (t : ℝ)
def J (x : ℤ) := flux (seen d t) x
def before (i : Site) := count (mid d t) (post d t) i
def after (i : Site) := count (post d t) (later d t) i

theorem rest (i) : count (prev d t) (mid d t) i = amp t (i 0)^2 ∧
    before d t i = amp t (i 0)^2 ∧ ∀ j, outflux h (probe (mid d t)) i j = 0 := by
  refine ⟨?_,?_,fun j => ?_⟩
  · simp [count,charge,probe,earlier,here,Complex.mul_im];ring
  · simp [before,count,charge,probe,here,u_after,Complex.mul_im];ring
  · rw [outflux,now_area]
    simp [flat,Complex.mul_im]

theorem transport (i) : after d t i = amp t (i 0)^2 + J d t (i 0 + -1) - J d t (i 0) := by
  have e := tracer_balance (mid d t) (post d t) i
  rw [cut _ _ (next_area d t)] at e
  change before d t i - after d t i = J d t (i 0) - J d t (i 0 + -1) at e
  rw [(rest d t i).2.1] at e
  linarith only [e]

theorem J_formula (x : ℤ) : J d t x =
    6*h^2*(2/361) * plasma d t x * plasma d t (x+1) *
    (disp d t (x+1)*amp t x - disp d t x*amp t (x+1)) := by
  simp [J,flux,seen,Complex.mul_im,Complex.mul_re]
  ring

theorem off (x : ℤ) (hx : x < -1 ∨ 1 < x) : J d t x = 0 := by
  rw [J_formula,amp,amp,ite_eq_right (by omega),ite_eq_right (by omega)]
  ring

end Dent.Sheets
