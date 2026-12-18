/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RecoveryBulk

noncomputable section
namespace Dent.Recovery
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Dent.Late (inside inc outer)

/-- First passage for the uniform interior. -/
def fell (d : ℝ) (n : ℕ) := bulk d (n+1) ≤ d/2

theorem eventual {d : ℝ} (p : 0 < d) (q : d < 19) : ∃ n, fell d n := by
  have a := low_pos p q
  obtain ⟨n,b⟩ := exists_nat_gt (d / lower d)
  have g := (div_lt_iff₀ a).mp b
  by_contra h
  push Not at h
  have z (j : ℕ) : d/2 < bulk d (j+1) := lt_of_not_ge (h j)
  have v := (estimates p q n (fun j _ => z j)).2.2.1
  have l : (n:ℝ)/2 ≤ tri n := by unfold tri;nlinarith [sq_nonneg (n:ℝ)]
  linarith only [v,g,z n,mul_le_mul_of_nonneg_right l a.le]

theorem onset {d : ℝ} (p : 0 < d) (q : d < 19) :
    ∃ n, first (fell d) n := by
  classical
  have k := eventual p q
  exact ⟨Nat.find k,Nat.find_spec k,fun _ => Nat.find_min k⟩

theorem prior {d : ℝ} (p : 0 < d) (q : d < 19) {n : ℕ}
    (h : first (fell d) n) {j : ℕ} (b : j < n) :
    d/2 < bulk d (j+1) ∧ bulk d (j+1) ≤ d := by
  have k := (estimates p q j (fun t u => lt_of_not_ge (h.2 t (by omega)))).2.2.1
  have x := mul_nonneg (show 0 ≤ tri j by unfold tri;positivity) (low_pos p q).le
  exact ⟨lt_of_not_ge (h.2 j b),by linarith⟩

theorem bounds {d : ℝ} (p : 0 < d) (q : d < 19) {n : ℕ}
    (h : first (fell d) n) :
    d/2 ≤ tri n * upper d ∧ ∀ j < n, tri j * lower d < d/2 := by
  have a := (estimates p q n fun j b => (prior p q h b).1).2.2.2
  have z : bulk d (n+1) ≤ d/2 := h.1
  refine ⟨by linarith,?_⟩
  intro j u
  have g := (estimates p q j fun t b => (prior p q h (lt_trans b u)).1).2.2.1
  linarith only [g,(prior p q h u).1]

theorem interior_before {d : ℝ} (p : 0 < d) (q : d < 19) {n : ℕ}
    (h : first (fell d) n) {r j : ℕ} (w : j ≤ r) (b : j < n) :
    ¬reached r d j := by
  obtain ⟨l,k⟩ := prior p q h b
  apply before <;> rw [center r d j w] <;> linarith

theorem saturation {d : ℝ} (p : 0 < d) (q : d < 19) {n : ℕ}
    (h : first (fell d) n) (r : ℕ) (w : n ≤ r) : half r d n := by
  refine ⟨crosses ?_,fun j b => interior_before p q h (by omega) b⟩
  rw [center r d n w]
  exact h.1

/-- Increasing the half-width indefinitely at fixed depth cannot
make the central half-time increase indefinitely. -/
theorem ceiling {d : ℝ} (p : 0 < d) (q : d < 19) :
    ∃ n, (∀ r ≥ n, half r d n) ∧
      (∀ r j, j ≤ r → j < n → ¬reached r d j) ∧
      d/2 ≤ tri n * upper d ∧ ∀ j < n, tri j * lower d < d/2 := by
  obtain ⟨n,h⟩ := onset p q
  exact ⟨n,saturation p q h,fun _ _ => interior_before p q h,bounds p q h⟩

end Dent.Recovery
