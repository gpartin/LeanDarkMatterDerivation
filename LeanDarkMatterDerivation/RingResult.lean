/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingMirror

import LeanDarkMatterDerivation.RingClock

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Dent.Compact (enclosure)
open Dent.Inference.Region (enclosed)

theorem equal_response (a b : ℂ) (ha : wt a = 1) (hb : wt b = 1) :
    (∀ i, energy a b i = energy 1 1 i) ∧
    (∀ n z, (runRing a b n).p (axis z) = 0) ∧
    axialFlow a b 1 = 0 ∧ axialFlow a b 2 = 0 ∧
    axialFlow a b 3 = axialFlow 1 1 3 ∧ axialFlow a b 3 < 0 ∧
    inferred a b = inferred 1 1 ∧
    101 < inferred a b ∧ inferred a b < 102 ∧ 722 ≤ cost a b := by
  obtain ⟨p,q⟩ := early_quiet a b 1 ha hb
  refine ⟨matched_energy _ _ _ _ (ha.trans unit1.symm) (hb.trans unit1.symm),
    axial a b,p,q,?_,?_,?_,comparison a b ha hb⟩
  · rw [universal a b 1 ha hb,universal 1 1 1 unit1 unit1]
  · rw [universal a b 1 ha hb];exact sign
  · rw [sum_reading a b ha hb,sum_reading 1 1 unit1 unit1]

attribute [local irreducible] axialFlow inferred cost energy runRing

/-- The same compact launch supplies the closed current, isolated probe,
matched control and finite-region budget. No assertion of late-time attraction. -/
theorem ring_test :
    Stage1.FreelyEvolves h (fun n => fields (runRing 1 (-I) n)) ∧
    (∃ x y, 0 < x ∧ 0 < y ∧ loopFlow (startRing 1 (-I)) x ∧ loopFlow (second 1 (-I)) y ∧
      loopFlow (startRing 1 1) 0 ∧ loopFlow (second 1 1) 0) ∧
    (∀ i, energy 1 (-I) i = energy 1 1 i) ∧
    (∀ n z, (runRing 1 (-I) n).p (axis z) = 0) ∧
    (∀ n, axialFlow 1 (-I) n = axialFlow 1 I n) ∧
    axialFlow 1 (-I) 1 = 0 ∧ axialFlow 1 (-I) 2 = 0 ∧
    axialFlow 1 (-I) 3 = axialFlow 1 1 3 ∧ axialFlow 1 (-I) 3 < axialFlow 0 0 3 ∧
    0 < inferred 1 (-I) ∧ inferred 1 (-I) < cost 1 (-I) ∧
    (∀ n, enclosed (enclosure (2+n+1)) (deltaClock 1 (-I) n) = 0) := by
  have g : wt (-I) = 1 := by rw [show wt (-I) = wt I from Complex.normSq_neg _,unitI]
  obtain ⟨w,p,q,r,j,s,_,t,u,v⟩ := equal_response 1 (-I) unit1 g
  refine ⟨free _ _,turns,w,p,direction_blind 1 I,q,r,j,?_,lt_trans (by norm_num) t,
    lt_trans u (lt_of_lt_of_le (by norm_num) v),cancellation 1 (-I)⟩
  exact lt_of_lt_of_eq s reference.symm

end Dent.Ring
