/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Through

import LeanDarkMatterDerivation.Duo

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


variable (d : ProfileData) (t : ℝ)

/-- A pulse occupying two adjacent planes, in component 1 of Ψ. -/
def amp (x : ℤ) := if x = 0 ∨ x = 1 then t else 0
def start (n : ℕ) (k : ℂ) : Duo :=
  ⟨(medium d n).p,flat (fun x => (amp t x:ℂ)*k),(medium d n).c⟩
def prev := start d t 0 (-I)
def mid := start d t 1 1
def post := tick (prev d t) (mid d t)
def later := tick (mid d t) (post d t)
def field (x : ℤ) := level d x * amp t x
def curvature (x : ℤ) :=
  12*field d t x - 6*(field d t (x + -1)+field d t (x+1))
def plasma (x : ℤ) :=
  level d x - h^2 * (amp t x ^ 2 * level d x + 2/361 * amp t x * curvature d t x)
def disp (x : ℤ) :=
  2*amp t x - h^2*((level d x ^ 2 + amp t x ^ 2 + load d x)*amp t x +
    2/361 * level d x * curvature d t x)
def seen (x : ℤ) := (plasma d t x:ℂ) * ((disp d t x:ℂ) + amp t x * I)

theorem here (i) : (mid d t).u i = (amp t (i 0):ℂ) := by simp [mid,start,flat]
theorem earlier (i) : (prev d t).u i = (amp t (i 0):ℂ)*(-I) := rfl
theorem now_area : area (probe (mid d t)) = flat (fun x => (field d t x:ℂ)) := by
  funext i
  simp only [area,probe,here,flat,field,Complex.ofReal_mul]
  rfl
theorem curve (i) : lap (area (probe (mid d t))) i = (curvature d t (i 0):ℂ) := by
  rw [now_area,flat_lap];unfold curvature;push_cast;rfl

theorem nowRow : row (mid d t) = medium d 1 := rfl
theorem pMass (i) : wt ((mid d t).p i) = load d (i 0) := power d 1 i
theorem cMass (i) : wt ((mid d t).c i) = level d (i 0)^2 := cPower d 1 i
theorem level_mid (i) : (mid d t).c i = (level d (i 0):ℂ) := rfl
theorem level_prev (i) : (prev d t).c i = (level d (i 0):ℂ) := rfl

theorem c_after (i) : (post d t).c i = (plasma d t (i 0):ℂ) := by
  simp only [post,tick,reaction,nowRow,radial,curve,level_mid,level_prev,here,wt,
    Complex.normSq_ofReal,Complex.star_def,Complex.conj_ofReal,plasma]
  push_cast;ring

theorem u_after (i) :
    (post d t).u i = (disp d t (i 0):ℂ) + amp t (i 0) * I := by
  have u : wt ((mid d t).u i) = amp t (i 0)^2 := by
    rw [here,wt,Complex.normSq_ofReal]; ring
  simp only [post,tick,right,ap,curve,pMass]
  simp only [probe,cMass,u]
  simp only [level_mid,here,earlier,Complex.star_def,Complex.conj_ofReal,disp]
  push_cast;ring

theorem next_area : area (probe (post d t)) = flat (seen d t) := by
  funext i
  simp only [area,probe,c_after,u_after,flat,seen]

end Dent.Sheets
