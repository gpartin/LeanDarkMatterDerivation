/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RecoveryTime

import LeanDarkMatterDerivation.RecoverySmall

noncomputable section
namespace Dent.Recovery
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Dent.Late (inside inc outer)

def sizeTime (d : ℝ) (n : ℕ) := (n:ℝ)*(n+1)*d^4

theorem band {d : ℝ} (p : 0 < d) (q : d ≤ 1) {n : ℕ}
    (h : first (fell d) n) :
    1300 ≤ sizeTime d n ∧ ∀ j < n, sizeTime d j < 60000 := by
  obtain ⟨a,b⟩ := bounds p (by linarith) h
  obtain ⟨l,u⟩ := shallow p q
  constructor
  · have g := a.trans (mul_le_mul_of_nonneg_left u (show 0 ≤ tri n by unfold tri;positivity))
    apply (mul_le_mul_iff_right₀ p).mp
    unfold tri at g
    unfold sizeTime
    linarith only [g]
  · intro j hj
    have g := lt_of_le_of_lt (mul_le_mul_of_nonneg_left l
      (show 0 ≤ tri j by unfold tri;positivity)) (b j hj)
    apply (mul_lt_mul_iff_right₀ p).mp
    unfold tri at g
    unfold sizeTime
    linarith only [g]

theorem window {d : ℝ} (p : 0 < d) (q : d ≤ 1) {l u : ℕ}
    (a : sizeTime d l < 1300) (b : 60000 ≤ sizeTime d u) :
    ∃ n, l < n ∧ n ≤ u ∧ (∀ r ≥ n, half r d n) ∧
      (∀ r j, j ≤ r → j ≤ l → ¬reached r d j) := by
  obtain ⟨n,h⟩ := onset p (by linarith)
  obtain ⟨k,m⟩ := band p q h
  have g : l < n := by
    by_contra! t
    have v : sizeTime d n ≤ sizeTime d l := by unfold sizeTime;gcongr
    exact (not_lt.mpr (k.trans v)) a
  have z : n ≤ u := le_of_not_gt fun e => (not_lt.mpr b) (m u e)
  exact ⟨n,g,z,saturation p (by linarith) h,fun _ _ f j =>
    interior_before p (by linarith) h f (j.trans_lt g)⟩

theorem one_unit :
    ∃ n, 35 < n ∧ n ≤ 245 ∧ (∀ r ≥ n, half r 1 n) ∧
      (∀ r j, j ≤ r → j ≤ 35 → ¬reached r 1 j) :=
  window (by norm_num) le_rfl (by norm_num [sizeTime]) (by norm_num [sizeTime])

theorem tenth_unit :
    ∃ n, 3605 < n ∧ n ≤ 24495 ∧ (∀ r ≥ n, half r (1/10) n) ∧
      (∀ r j, j ≤ r → j ≤ 3605 → ¬reached r (1/10) j) :=
  window (by norm_num) (by norm_num) (by norm_num [sizeTime]) (by norm_num [sizeTime])

end Dent.Recovery
