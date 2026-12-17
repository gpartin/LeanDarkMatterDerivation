/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.SheetClock

import LeanDarkMatterDerivation.MeasuredShift

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open Filter

/-- Sign criterion for the full cut, using the local two-sample meter. -/
theorem threshold (d : ProfileData) (t : ℝ) (p : 0 < t) (s : t ≤ 1) :
    J d t 0 < 0 ↔ d.m < 385 * meter (mid d t) (post d t) := by
  have ha := d.inside
  have hb := ha.trans d.deep
  have u := remains t ha hb p s
  have v := remains t hb ha p s
  have pos : 0 < k*h^2*t^2*depth d.a d.b t*depth d.b d.a t := by
    unfold k h
    positivity
  rw [central_flux,neg_neg_iff_pos,mul_pos_iff_of_pos_left pos,clock_bridge _ _ p,
    clock_sq,clock_sq,show level d (O 0) = d.a from rfl,show level d (R 0) = d.b from rfl]
  unfold contrast
  constructor <;> intro e <;> linarith

attribute [local irreducible] exampleData cross count prev mid now moved meter Q wt outflux

local notation "D₀" => exampleData

/-- One unrestricted history with its freely evolving, initially flat χ control.
The support bound is for every layer up to N. The transport refers to the first
response, measured on the (2,3) pair of committed layers. -/
def SheetWitness (N : ℕ) (t : ℝ) : Prop :=
  (0 < t) ∧
  (Stage1.FreelyEvolves h (fun n => fields (test D₀ t n))) ∧
  (Stage1.FreelyEvolves h (fun n => fields (history (old D₀ t) (now D₀ t) n))) ∧
  (∀ n ≤ N, supported (test D₀ t n)) ∧
  (∀ i, count (prev D₀ t) (mid D₀ t) i = amp t (i 0)^2 ∧
    before D₀ t i = amp t (i 0)^2 ∧ ∀ j, outflux h (probe (mid D₀ t)) i j = 0) ∧
  (meter (mid D₀ t) (post D₀ t) = clock (mid D₀ t) R ^ 2 - clock (mid D₀ t) O ^ 2) ∧
  (exampleData.m < 385 * meter (mid D₀ t) (post D₀ t)) ∧
  (cross (test D₀ t 2) < 0 ∧ 0 < cross (moved D₀ t)) ∧
  (0 < wt ((moved D₀ t).c O) ∧
    wt ((moved D₀ t).c O) < wt ((now D₀ t).c O) ∧
    wt ((now D₀ t).c R) < wt ((moved D₀ t).c R)) ∧
  (∀ i : Site, i 0 < -1 ∨ 2 < i 0 → count (test D₀ t 2) (test D₀ t 3) i = 0) ∧
  (0 < Q D₀ t (-1) ∧ 0 < Q D₀ t 0 ∧ 0 < Q D₀ t 1 ∧ 0 < Q D₀ t 2) ∧
  (t^2 < Q D₀ t (-1) + Q D₀ t 0) ∧
  (Q D₀ t 1 + Q D₀ t 2 < t^2) ∧
  ((Q D₀ t (-1) + Q D₀ t 0) + (Q D₀ t 1 + Q D₀ t 2) = 2*t^2) ∧
  (1/1000 < 1/2 - moment D₀ t / (2*t^2) ∧
    1/2 - moment D₀ t / (2*t^2) < 11/10000)

theorem trials (N : ℕ) : ∀ᶠ t in 𝓝[>] (0:ℝ), SheetWitness N t := by
  have z : ∀ᶠ t in 𝓝 (0:ℝ), t < 1 := gt_mem_nhds (by norm_num : (0:ℝ)<1)
  filter_upwards [self_mem_nhdsWithin,(finite_hold D₀ N).filter_mono nhdsWithin_le_nhds,
    small_signal.filter_mono nhdsWithin_le_nhds,z.filter_mono nhdsWithin_le_nhds]
    with t ht hold b small
  change 0 < t at ht
  obtain ⟨l,r,tot,_⟩ := incoming D₀ t deeper ht small.le
  refine ⟨ht,coupled_free (prev D₀ t) (mid D₀ t),coupled_free _ _,hold,rest _ _,
    clock_bridge _ _ ht,(threshold _ _ ht small.le).mp (into_sheet _ _ deeper ht small.le).1,
    inward_sign _ ht small.le,new_dent _ ht.le small.le,outside D₀ t,
    weights _ _ deeper ht small.le,l,r,tot,?_⟩
  rw [displacement D₀ t ht]
  exact b

theorem existence (N : ℕ) : ∃ t, SheetWitness (N+3) t := (trials (N+3)).exists


end Dent.Sheets
