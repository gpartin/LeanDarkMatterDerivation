/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.DynamicObserver
import LeanDarkMatterDerivation.DynamicPersistence
import LeanDarkMatterDerivation.DynamicPulse

noncomputable section
namespace Dent.Dynamic
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (EqualAt clip tick_eq inward)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.WakeTest.Scale (beat loading drive live)
open Dent.WakeTest.Budget (measure)

open Dent.Reload (scene past)
def contrastAt (d : ℕ) (i : Site) :=
  let w := past d true
  observed (w 3) (w 4) (w 5) i -
    account (logOf w) (fun n => beat (w n) (w (n+1))) 4 i

theorem material (d : ℕ) (hd : 7 ≤ d) {i} (hi : inside 1 i) :
    contrastAt d i = excess (scene d true) 1 i := by
  have a := Reload.link d 1 (by omega) hi
  have b := Reload.link d 2 (by omega) hi
  have c := Reload.link d 3 (by omega) hi
  unfold contrastAt
  dsimp only
  rw [audit (initial d true),Reload.actual_cost d hd hi]
  simp only [excess,Nat.reduceAdd,observed,powerAt,beat,a.1,a.2.1,b.1,b.2.1,c.1,c.2.1]

def cell (f : Site → ℝ) :=
  f (Reload.site 0 0) + f (Reload.site (-1) 0) +
  f (Reload.site 0 1) + f (Reload.site (-1) 1)

attribute [local irreducible] scene past observed contrastAt Reload.cost aperture logOf estimate cell sumAt excess
theorem shortfall (d) (hd : 7 ≤ d) : cell (contrastAt d) < 0 := by
  have t := under d hd true
  have a : inside 1 (Reload.site 0 1) := by intro i;fin_cases i <;> norm_num [Reload.site]
  have b : inside 1 (Reload.site (-1) 1) := by intro i;fin_cases i <;> norm_num [Reload.site]
  rw [cell,material d hd (Reload.loc (x := 0) (Or.inl rfl)),
    material d hd (Reload.loc (x := -1) (Or.inr rfl)),material d hd a,material d hd b]
  simp only [excess,Nat.reduceAdd,estimate,Reload.cost,Reload.bill] at t ⊢
  linarith only [t]

theorem late (d : ℕ) (ε : ℝ) (he : 0 < ε) (start : ℕ) :
    ∃ n ≥ start, sumAt (d+n+2) (excess (past d true) n) < ε := by
  unfold past
  exact no_floor d (weave moving (Reload.older true)) (weave moving (Reload.input true)) start ε he

theorem verdict (d) (hd : 7 ≤ d) :
    Stage1.FreelyEvolves h (fun n => fields (past d true n)) ∧
    (0 < ∑ j ∈ Finset.range 4, aperture (logOf (past d true)) (j+2) sensor) ∧
    cell (contrastAt d) < 0 ∧ estimate d false < Reload.cost d false 2 ∧
    (∀ ε : ℝ, 0 < ε → ∀ start : ℕ, ∃ n ≥ start,
      sumAt (d+n+2) (excess (past d true) n) < ε) := by
  exact And.intro (Reload.law_free d true).1
    (And.intro (measured d hd) (And.intro (shortfall d hd)
      (And.intro (under d hd false) (late d))))

end Dent.Dynamic
