/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.SheetBalance

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


variable (d : ProfileData)

theorem sq (x : ℂ) : star x * x = (wt x:ℂ) := by rw [Complex.star_def,Complex.conj_mul',wt,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]

theorem substrate (n i) : (medium d n).c i = (level d (i 0):ℂ) := rfl

theorem cPower (n i) : wt ((medium d n).c i) = level d (i 0)^2 := by
  rw [substrate,wt,Complex.normSq_ofReal,sq_ofReal]
  where
    sq_ofReal (x : ℝ) : x*x=x^2 := by ring

theorem radial (n i) : ac (medium d n) i = 0 := by
  rw [ac,power,cPower,area_eig,χlap]
  have k : star ((medium d n).p i) * (20 * area (medium d n) i) =
      20 * (medium d n).c i * (load d (i 0):ℂ) := by
    rw [← power d n i,← sq,area];ring
  rw [show (2:ℂ)/361 * star ((medium d n).p i) * (20*area (medium d n) i) =
    2/361*(star ((medium d n).p i)*(20*area (medium d n) i)) by ring,k,substrate]
  have bal : -(load d (i 0) + 3*(level d (i 0)^2-361)^5/19^8)*level d (i 0) -
      2/361*(20*level d (i 0)*load d (i 0)) - 2*(12*(level d (i 0)-level d (i 0+1))) = 0 := by
    by_cases b : i 0%2 = 0
    · simp only [level,load,b,ite_true,show (i 0+1)%2 ≠ 0 by omega,ite_false]
      have t := d.held
      unfold lift at t
      linear_combination -t
    · simp only [level,load,b,ite_false,show (i 0+1)%2 = 0 by omega,ite_true]
      have t := d.gap
      unfold lift at t
      linear_combination t
  have e := congrArg Complex.ofReal bal
  push_cast at e ⊢
  exact e

theorem oscillate (n i) : ap (medium d n) i = -(freq d:ℂ)*(medium d n).p i := by
  rw [ap,power,cPower,area_eig,area,substrate]
  by_cases b : i 0 % 2 = 0
  · simp only [level,load,b,ite_true,Complex.star_def,Complex.conj_ofReal,freq]
    push_cast; ring
  · simp only [medium,along,stripe,b,ite_false,mul_zero,zero_mul,sub_zero]

theorem recurrence (n : ℕ) :
    medium d (n+2) = step h (medium d n) (medium d (n+1)) := by
  suffices p : (medium d (n+2)).p = (step h (medium d n) (medium d (n+1))).p by
    have c : (medium d (n+2)).c = (step h (medium d n) (medium d (n+1))).c := by
      funext i; simp only [step,radial,substrate];ring
    exact congrArg₂ Slice.mk p c
  funext i
  simp only [step,oscillate]
  simp only [medium,along,pow_add,(phase_laws d).2]
  push_cast;ring

theorem free_carrier : Stage1.FreelyEvolves h (fun n => native (medium d n)) := by
  intro n
  simp only [recurrence]
  exact native_step _ _ _

theorem through (n) : outflux h (medium d n) O 3 = h^2*(2/361)*2*(d.a^2*d.m) := by
  have p : (medium d n).p (nb O 3) = (medium d n).p O * (-I) := by
    simp [medium,along,nb,O,infiniteGeometry,c19Coord]
  have w : star ((medium d n).p O) * (medium d n).p O = (d.m:ℂ) := by
    rw [sq,power];simp [load,O]
  have e : star (area (medium d n) (nb O 3)) * area (medium d n) O =
      ((d.a^2*d.m:ℝ):ℂ)*I := by
    simp only [area_eq,p]
    simp only [star_mul,Complex.star_def,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
    rw [Complex.star_def] at w
    push_cast
    rw [← w];ring
  rw [outflux,e]
  rw [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re]
  norm_num [c19Weight]

theorem maintained :
    Stage1.FreelyEvolves h (fun n => native (medium d n)) ∧
    ∀ n, 0 < outflux h (medium d n) O 3 ∧
      (medium d n).c O = (d.a:ℂ) ∧ (medium d n).c R = (d.b:ℂ) ∧
      ac (medium d n) O = 0 ∧
      0 < lift d.a * d.a + 24*(d.b-d.a) := by
  refine ⟨free_carrier d, fun n => ⟨?_,by rw [substrate]; rfl,by rw [substrate];rfl,radial d n O,?_⟩⟩
  · rw [through]; unfold h; have ha := d.inside; have := d.loaded; positivity
  · rw [← d.held];have ha := d.inside;have := d.loaded;positivity

end Dent.Sheets
