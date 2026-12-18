/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RecoveryBulk

noncomputable section
namespace Dent.Recovery
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Dent.Late (inside inc outer)

/-- At first contact the spring alone carries the discrepancy. Every
nonlinear local term cancels because the two current central values agree. -/
theorem first_signal (r : ℕ) {d : ℝ} (p : 0 < d) (n : ℕ) :
    ∀ {a i}, a+n = r+1 → inside a i →
      depth r d (n+1) i ≤ bulk d (n+1) ∧
      (i 0 = (a:ℤ) → (4/361:ℝ)^n*d ≤ bulk d (n+1) - depth r d (n+1) i) := by
  induction n with
  | zero =>
    intro a i g _
    rw [depth,bulk,initial,pow_zero,one_mul]
    split
    · rename_i h
      exact ⟨le_rfl,fun t => by have := (abs_le.mp (h 0)).2;omega⟩
    · exact ⟨p.le,fun _ => by simp⟩
  | succ n ih =>
    intro a i g h
    let diff : Shape := fun j => bulk d (n+1) - depth r d (n+1) j
    have nonneg (j) : 0 ≤ diff (nb i j) :=
      sub_nonneg.mpr (ih (by omega) (outer h j)).1
    have sub : bulk d (n+2) - depth r d (n+2) i = Point.N diff i := by
      have t : Point.N diff i =
          (2/361)*(24*bulk d (n+1) - around (depth r d (n+1)) i) := by
        simp only [Point.N,diff,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total_weight,around]
      rw [t,depth,advance,cone r d (n+1) (by omega) (by omega) h,
        cone r d n (by omega) (by omega) h,bulk]
      ring
    change depth r d (n+2) i ≤ bulk d (n+2) ∧ _
    constructor
    · apply sub_nonneg.mp
      rw [sub,Point.N]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (weight_pos j).le (nonneg j))
    · intro side
      have next : nb i 0 0 = ((a+1:ℕ):ℤ) := by
        change i 0 + 1 = _;omega
      have path : (4/361:ℝ)^n*d ≤ diff (nb i 0) :=
        (ih (by omega) (outer h 0)).2 next
      have t : c19Weight 0*diff (nb i 0) ≤ ∑ j, c19Weight j * diff (nb i j) :=
        Finset.single_le_sum (f := fun j => c19Weight j * diff (nb i j))
          (fun j _ => mul_nonneg (weight_pos j).le (nonneg j)) (Finset.mem_univ 0)
      rw [show c19Weight 0 = 2 from rfl] at t
      rw [sub,Point.N,pow_succ]
      linarith only [t,path]

theorem sharp (r : ℕ) {d : ℝ} (p : 0 < d) :
    (∀ j ≤ r, depth r d (j+1) O = depth (r+1) d (j+1) O) ∧
    depth r d (r+2) O < depth (r+1) d (r+2) O := by
  constructor
  · intro j h
    rw [center _ _ j h,center _ _ j (by omega)]
  · have a := (first_signal r p (r+1) (by omega) (origin 0)).2 rfl
    rw [center (r+1) d (r+1) le_rfl]
    exact sub_pos.mp (lt_of_lt_of_le (by positivity) a)

end Dent.Recovery
