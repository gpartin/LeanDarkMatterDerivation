/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Wake

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate

/-- Difference of two solutions, including all nonlinear force terms. -/
def gap (q r : ℕ → Slice) (i : Site) (m k : ℕ) := (q (m+k)).c i - (r (m+k)).c i
def force (q r : ℕ → Slice) (i : Site) (m k : ℕ) :=
  ac (q (m+k+1)) i - ac (r (m+k+1)) i

def Evolves (q : ℕ → Slice) : Prop := ∀ n, q (n+2) = step h (q n) (q (n+1))

theorem packet_evolves (x : Slice) : Evolves (packet x) := by
  intro n; unfold packet; rw [run]

theorem control_evolves : Evolves (fun _ => vac) := fun _ => resting.symm

variable {q r : ℕ → Slice}

theorem gap_step (hq : Evolves q) (hr : Evolves r) (i : Site) (m k : ℕ) :
    gap q r i m (k+2) - gap q r i m (k+1) =
      gap q r i m (k+1) - gap q r i m k + (h:ℂ)^2 * force q r i m k := by
  unfold gap force
  rw [← Nat.add_assoc, ← Nat.add_assoc, hq (m+k), hr (m+k)]
  simp only [step]
  ring

theorem velocity_sum (hq : Evolves q) (hr : Evolves r) (i : Site) (m k : ℕ) :
    gap q r i m (k+1) - gap q r i m k =
      gap q r i m 1 - gap q r i m 0 +
      (h:ℂ)^2 * ∑ j ∈ Finset.range k, force q r i m j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gap_step hq hr i m k, ih, Finset.sum_range_succ]
    ring

def memory (f : ℕ → ℂ) (k : ℕ) :=
  ∑ j ∈ Finset.range k, ((k:ℂ)-(j:ℂ)) * f j

theorem memory_succ (f : ℕ → ℂ) (k : ℕ) :
    memory f (k+1) = memory f k + (∑ j ∈ Finset.range k, f j) + f k := by
  unfold memory
  rw [Finset.sum_range_succ,← Finset.sum_add_distrib]
  push_cast
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

/-- m is the layer *before* clearance. No averaging, linearization or held field. -/
theorem accumulated (hq : Evolves q) (hr : Evolves r) (i : Site) (m k : ℕ) :
    gap q r i m (k+1) = gap q r i m 1 + (k:ℂ)*(gap q r i m 1 - gap q r i m 0) +
      (h:ℂ)^2 * memory (force q r i m) k := by
  induction k with
  | zero => simp [memory]
  | succ k ih =>
    have hv := velocity_sum hq hr i m (k+1)
    rw [Finset.sum_range_succ] at hv
    rw [sub_eq_iff_eq_add.mp hv,ih,memory_succ]
    push_cast
    ring

theorem memory_bound (f : ℕ → ℂ) (k : ℕ) (M : ℝ) (hf : ∀ j < k, ‖f j‖ ≤ M) :
    ‖memory f k‖ ≤ k*(k+1)*M/2 := by
  induction k with
  | zero => simp [memory]
  | succ k ih =>
    rw [memory_succ]
    have hs : ‖∑ j ∈ Finset.range k, f j‖ ≤ k*M := by
      refine (norm_sum_le _ _).trans ?_
      simpa using (Finset.sum_le_sum (s := Finset.range k) (g := fun _ => M)
        (f := fun j => ‖f j‖) (fun j hj => hf j (by simp at hj; omega)))
    have h1 := (norm_add_le (memory f k) (∑ j ∈ Finset.range k, f j)).trans
      (add_le_add (ih (fun j hj => hf j (by omega))) hs)
    refine (norm_add_le _ _).trans ((add_le_add h1 (hf k (by omega))).trans ?_)
    push_cast
    exact le_of_eq (by ring)

end Dent
