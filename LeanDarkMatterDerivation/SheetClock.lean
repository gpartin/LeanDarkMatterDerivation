/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Hold

import LeanDarkMatterDerivation.PatchTest
import LeanDarkMatterDerivation.Inward

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


variable (d : ProfileData) (t : ℝ)

def clock (v : Duo) (i : Site) := V37CycleClockLoad.clock (fields v) i

/-- In-phase amplitude ratio from two probe samples, with no χ input. -/
def ratioAt (v w : Duo) (i : Site) :=
  (star (v.u i) * w.u i).re / wt (v.u i)

def meter (v w : Duo) :=
  ((ratioAt v w O - ratioAt v w R)/h^2 + (wt (v.p O)-wt (v.p R)))/(361+24)

theorem local_ratio (i : Site) (p : 0 < t) (pos : i 0 = 0 ∨ i 0 = 1) :
    ratioAt (mid d t) (post d t) i = disp d t (i 0)/t := by
  rw [ratioAt,here,u_after,amp,ite_eq_left pos]
  simp [wt,Complex.mul_re]
  field_simp

theorem clock_sq (i : Site) :
    clock (mid d t) i ^ 2 = level d (i 0)^2/361 := by
  change (Real.sqrt (density (cz ((mid d t).c i))) / 19)^2 = _
  rw [den_c,cMass,div_pow,Real.sq_sqrt (sq_nonneg _)]
  norm_num

theorem clock_bridge (p : 0 < t) :
    meter (mid d t) (post d t) =
    clock (mid d t) R ^ 2 - clock (mid d t) O ^ 2 := by
  rw [meter,local_ratio _ _ O p (.inl rfl),local_ratio _ _ R p (.inr rfl),
    pMass,pMass,clock_sq,clock_sq,show O 0 = 0 from rfl,show R 0 = 1 from rfl]
  rw [← sub_div,← neg_sub, Dent.Sheets.slope d t]
  have hh : h ≠ 0 := by unfold h;norm_num
  rw [show load d 0 = d.m from rfl,show load d 1 = 0 from rfl,
    show level d 0 = d.a from rfl,show level d 1 = d.b from rfl,contrast]
  field_simp
  ring

theorem positive_meter (p : 0 < t) : 0 < meter (mid d t) (post d t) := by
  rw [clock_bridge _ _ p,clock_sq,clock_sq,show level d (O 0) = d.a from rfl,
    show level d (R 0) = d.b from rfl]
  nlinarith [d.deep,d.inside]

end Dent.Sheets
