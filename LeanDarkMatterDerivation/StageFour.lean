/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CostLast
import LeanDarkMatterDerivation.CostIdentity
import LeanDarkMatterDerivation.ReportBound
import LeanDarkMatterDerivation.Observation

noncomputable section
namespace Dent.WakeTest.Budget
open Dent.Ring.Return Dent.WakeTest.Memory


attribute [local irreducible] observer report expense two threeF four five field
  floorN cap price normalizer

set_option maxHeartbeats 1000000

theorem reading2 :
    23856/1000 < observer 2 ∧ observer 2 < 26617/1000 ∧
    36257/100 < expense 2 ∧ expense 2 < 36258/100 := by
  have h := price_interval (n := 2) (m := d) (X := two) (Y' := threeF)
    (l := 36257) (u := 36258) dp encode2 encode3 exact2.1
  have g := report_interval (n := 2) (m := d) (X := two)
    (l := 568) (u := 619) dp encode2 (by decide) exact2.2
  rw [report_eq 2 (by decide) (by decide)]
  norm_num at h g ⊢
  exact ⟨g.1,g.2,h⟩

theorem reading3 :
    50064/1000 < observer 3 ∧ observer 3 < 55384/1000 ∧
    40958/100 < expense 3 ∧ expense 3 < 40959/100 := by
  have h := price_interval (n := 3) (m := e) (X := threeF) (Y' := four)
    (l := 40958) (u := 40959) ep encode3 encode4 exact3.1
  have g := report_interval (n := 3) (m := e) (X := threeF)
    (l := 1192) (u := 1288) ep encode3 (by decide) exact3.2
  rw [report_eq 3 (by decide) (by decide)]
  norm_num at h g ⊢
  exact ⟨g.1,g.2,h⟩

theorem reading4 :
    103572/1000 < observer 4 ∧ observer 4 < 114466/1000 ∧
    73845/100 < expense 4 ∧ expense 4 < 73846/100 := by
  have h := price_interval (n := 4) (m := f) (X := four) (Y' := five)
    (l := 73845) (u := 73846) f_pos encode4 encode5 exact4.1
  have g := report_interval (n := 4) (m := f) (X := four)
    (l := 2466) (u := 2662) f_pos encode4 (by decide) exact4.2
  rw [report_eq 4 (by decide) (by decide)]
  norm_num at h g ⊢
  exact ⟨g.1,g.2,h⟩

/-- A positive response and a strict underestimate at every planned reading.
The meter is the ordinary static inverse applied to material records on
the transient. Its original equilibrium calibration is a separate question. -/
theorem stage_four (n : ℕ) (l : 2 ≤ n) (u : n ≤ 4) :
    (∀ s i, localRead s n i = Sheets.clock (field s n) i) ∧
    observer n = report n ∧ 0 < observer n ∧ 6 * observer n < expense n ∧
    observer n < expense n := by
  refine ⟨fun s i => read_eq s n i l u,report_eq n l u,?_⟩
  interval_cases n
  · obtain ⟨a,b,c,_⟩ := reading2
    exact ⟨by linarith only [a],by linarith only [b,c],by linarith only [b,c]⟩
  · obtain ⟨a,b,c,_⟩ := reading3
    exact ⟨by linarith only [a],by linarith only [b,c],by linarith only [b,c]⟩
  · obtain ⟨a,b,c,_⟩ := reading4
    exact ⟨by linarith only [a],by linarith only [b,c],by linarith only [b,c]⟩

theorem no_excess :
    ¬ ∃ n, 2 ≤ n ∧ n ≤ 4 ∧ expense n ≤ observer n := by
  rintro ⟨n,l,u,h⟩
  exact (stage_four n l u).2.2.2.2.not_ge h

end Dent.WakeTest.Budget
