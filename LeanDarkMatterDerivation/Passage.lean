/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Launch

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate
open Complex (I)

/-- The launch carries the two-layer Ψ charge at exactly one site. -/
theorem before_charge (B : ℂ) (i : Site) :
    charge (launch B) now i = if i = O then 4/361 else 0 := by
  by_cases ho : i = O
  · subst i
    norm_num [charge,launch,now,wave,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  by_cases hr : i = R
  · subst i
    norm_num [charge,launch,now,wave,R_ne,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  simp [charge,now,wave,ho,hr]

/-- The same charge now resides only at the neighboring face. -/
theorem after_charge (B : ℂ) (i : Site) :
    charge now (released B) i = if i = R then 4/361 else 0 := by
  by_cases ho : i = O
  · subst i
    simp [charge,source_empty,Ne.symm R_ne]
  by_cases hr : i = R
  · subst i
    rw [charge,receiver]
    norm_num [now, wave_R, Complex.div_re,Complex.div_im,Complex.normSq_apply]
  simp [charge,now,wave,ho,hr]

theorem single_outlet (d : C19Neighbor) :
    outflux h now O d = if d = 0 then 4/361 else 0 := by
  by_cases hd : d = 0
  · subst d
    change h^2 * (2/361) * c19Weight 0 * (star (area now R) * area now O).im = _
    norm_num [area,now,h,c19Weight]
  · simp [outflux,area,now,wave,face0,faceR,hd]

/-- A second committed layer distinguishes exact local clearance from a node. -/
theorem return_formula (B : ℂ) :
    (after B).p O = -1 + (2/130321)*star dent * (2*(star dent * (4/361)) + 22*(19*B)) := by
  have hA : lap (area (released B)) O =
      24 * area (released B) O - (2 * (star dent * (4/361)) + 22*(19*B)) := by
    apply pair_mean
    intro d
    by_cases hd : d = 0
    · subst d
      change area (released B) R = _
      simp [area,dent_R,receiver]
    · obtain ⟨hp,hc⟩ := release_other B d hd
      simp [hd,area,hp,hc]
  simp only [after,step,ap,hA,area,source_empty,dent_O]
  simp [now,h]
  ring

/-- An analytic choice of *initial* neutral quadrature, solving the return equation.
It neither reads nor changes a field after launch. -/
def launchBias : ℂ :=
  ((130321/2) / star dent - 2*(star dent * (4/361))) / (22*19)

theorem empty_twice : (after launchBias).p O = 0 := by
  have hn : star dent ≠ 0 := by
    have dn : dent ≠ 0 := by
      intro eq
      have t := dent_strict.1
      simp [eq,wt] at t
    simpa using dn
  rw [return_formula]
  unfold launchBias
  field_simp
  ring

theorem later_c (B : ℂ) :
    (after B).c O = 2*dent-19 + (1/361:ℂ) *
      (-((3*(wt dent - 361)^5/19^8 : ℝ) : ℂ)*dent -
        2*(24*dent - (2*star dent + 22*19))) := by
  have hC := pair_mean (released B).c (star dent) 19 (by
    intro d
    by_cases hd : d = 0
    · subst d; exact dent_R B
    · simpa [hd] using (release_other B d hd).2)
  simp only [after,step,ac,hC,source_empty,dent_O]
  norm_num [now,h,wt]

theorem later_dent (B : ℂ) : 0 < wt ((after B).c O) ∧ wt ((after B).c O) < wt dent := by
  rw [later_c]
  norm_num [wt,dent,Complex.normSq_apply,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im]

end Dent
