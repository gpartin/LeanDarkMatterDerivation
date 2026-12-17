/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CompactCost

noncomputable section
namespace Dent.Compact
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy D background_interior)
open Dent.Inference.Region (enclosed)

def excess (k n : ℕ) := inward (trial k travel n) R - inward (trial k standing n) R

/-- Every temporal sum in the region of validity vanishes, even if the observation
times are nonconsecutive and their weights have either sign. -/
theorem integrated (k : ℕ) (w : ℕ → ℝ) (window : Finset ℕ)
    (bound : ∀ n ∈ window, 2+n ≤ k) :
    ∑ n ∈ window, w n * excess k n = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  have r : inside 1 R := outer (show inside 0 O from by intro a;simp [O]) 0
  rw [excess,trial,trial,signal_eq k travel standing prior launch n (bound n hn) r,sub_self,mul_zero]

theorem initial_cost (k : ℕ) (e : Pattern) :
    nativeEnergy (fields (trial k e 0)) (fields (trial k e 1)) O -
    nativeEnergy (fields (refRun k 0)) (fields (refRun k 1)) O = 361/2 := by
  have hi : inside k O := by intro a; simp [O]
  rw [source_energy,(source k e O).2.1,ite_eq_left hi,show O 1 = 0 from rfl,e.base]
  norm_num [spot,O,wt]

/-- By the second response layer the first receiver already has some source Ψ.
It started outside, but it cannot be treated as permanently isolated. -/
theorem overlap (k : ℕ) (hk : 5 ≤ k) :
    (trial k travel 1).p R = 0 ∧ (trial k travel 2).p R = 8/361 := by
  have r : inside 1 R := outer (show inside 0 O from by intro a;simp [O]) 0
  constructor
  · rw [(source k travel R).2.1,show R 0 = 1 from rfl]
    simp [spot]
  · rw [trial,(core k travel prior launch 2 (by omega) r).1]
    change second.p 1 * travel.f 0 = _
    rw [travel.base,mul_one,boundary_data.2.1]

/-- The actual local energy increases while the nearby static inference decreases. -/
theorem deficit (k : ℕ) (hk : 5 ≤ k) :
    Inference.decode (observedSheet (trial k travel 2)) R -
      Inference.decode (observedSheet (refRun k 2)) R < 0 ∧
    0 < bill (trial k travel) - bill (refRun k) := by
  rw [negative_reading k hk,actual_cost k hk]
  have p : 0 < D := background_interior.2.1
  have q : 0 < dropC := by norm_num [dropC]
  exact ⟨neg_neg_of_pos (by positivity),by norm_num⟩

/-- Test of an extra inward signal caused by the transverse phase current.
The source is finite for each k. The comparison at R is valid through k−2,
while the full signed clock sum is controlled at every finite layer. -/
theorem compact_comparison (k : ℕ) (hk : 5 ≤ k) :
    (∀ e, Stage1.FreelyEvolves h (fun n => fields (trial k e n))) ∧
    Stage1.FreelyEvolves h (fun n => fields (refRun k n)) ∧
    (∀ i, nativeEnergy (fields (trial k travel 0)) (fields (trial k travel 1)) i =
      nativeEnergy (fields (trial k standing 0)) (fields (trial k standing 1)) i) ∧
    (∀ i, record (trial k travel 1) i = record (trial k standing 1) i) ∧
    (∀ i, (trial k travel 1).p i * (trial k travel 1).u i = 0) ∧
    (∀ i j, charge (row (trial k travel 0)) (row (trial k travel 1)) i = 0 ∧
      outflux h (probe (trial k travel 1)) i j = 0) ∧
    (0 < flow (trial k travel 1) ∧ 0 < flow (trial k travel 2) ∧
      0 < clock (trial k travel 2) O ^ 2 ∧
      clock (trial k travel 2) O ^ 2 < clock (trial k travel 2) R ^ 2 ∧
      clock (trial k travel 2) R ^ 2 < 1) ∧
    (∀ n, 2+n ≤ k → flow (trial k standing n) = 0 ∧
      inward (refRun k n) R = 0 ∧ excess k n = 0) ∧
    (inward (trial k travel 1) R = 0 ∧ inward (trial k travel 2) R = 0 ∧
      inward (trial k travel 3) R < 0) ∧
    (Inference.decode (observedSheet (trial k travel 2)) R -
      Inference.decode (observedSheet (refRun k 2)) R < 0 ∧
      0 < bill (trial k travel) - bill (refRun k)) ∧
    (∀ n, enclosed (enclosure (k+n+1)) (observedSheet (trial k travel n)) = 0) := by
  refine ⟨law k,ref_free k,equal_energy k travel standing,equal_start k travel standing,
    separation k travel,start_quiet k travel,loading k (by omega),?_,early k travel hk,
    deficit k hk,compensated k travel prior launch⟩
  intro n hn
  refine ⟨(distinction k n (by omega)).2,unbiased k n hn,?_⟩
  simpa using integrated k (fun _ => 1) {n} (by simpa using hn)

end Dent.Compact
