/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.LiveBounds

noncomputable section
namespace Dent.WakeTest.Scale
open Dent.Ring.Return
open Dent.Sheets hiding field
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G
open Dent.WakeTest.Memory Dent.WakeTest.Budget
open Inference.Region (ball)
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

/-- Reconstruction from material records only. The two initial χ layers
are fixed by the common preparation, even for the probe-only comparison. -/
def traceC (a : ℕ → Budget.Record) : ℕ → Field
  | 0 | 1 => flat
  | n+2 => fun i => 2*traceC a (n+1) i - traceC a n i + mark (traceC a (n+1)) (a (n+1)) i

theorem exact_trace (s n) : traceC (data s) n = (field s n).c := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact funext fun i => (initialC s i).1.symm
    | 1 => exact funext fun i => (initialC s i).2.symm
    | n+2 =>
      rw [traceC,ih (n+1) (by omega),ih n (by omega)]
      funext i
      rw [impulse]
      ring

def inferred (a b : ℕ → Budget.Record) (n : ℕ) :=
  ∑ i ∈ ball, (drive (traceC a n) (traceC a (n+1)) (traceC a (n+2)) i -
               drive (traceC b n) (traceC b (n+1)) (traceC b (n+2)) i)

theorem measured (n) :
    inferred (data true) (data false) n = response (n+1) := by
  simp only [inferred,exact_trace,live_history,response]

attribute [local irreducible] response data inferred expense loading

theorem flip :
    response 2 < expense 2 ∧ expense 3 < response 3 ∧ response 4 < expense 4 := by
  have x := read_bound dp encode2 low2
  have y := read_bound ep encode3 high3
  have z := read_bound f_pos encode4 low4
  norm_num at x y z
  exact ⟨by linarith only [x.2,reading2.2.2.1],by linarith only [y.1,reading3.2.2.2],
    by linarith only [z.2,reading4.2.2.1]⟩

theorem one_reading (n : ℕ) (l : 2 ≤ n) (u : n ≤ 4) :
    expense n < response n ↔ n = 3 := by
  interval_cases n
  · simp [not_lt.mpr flip.1.le]
  · simp [flip.2.1]
  · simp [not_lt.mpr flip.2.2.le]

/- An exact check of direct contact on the same histories. -/
set_option maxRecDepth 10000 in
theorem probe_present : 0 < ((threeF true).u O).mag := by decide +kernel

theorem overlap :
    0 < wt ((field true 1).p O) * wt ((field true 1).u O) ∧
    0 < wt ((field true 3).p O) * wt ((field true 3).u O) := by
  have a := norm_enc ((encode3 true).u O)
  have q : (0:ℝ) < (((threeF true).u O).mag:ℝ) := by exact_mod_cast probe_present
  rw [a] at q
  have k : 0 < wt ((field true 3).u O) :=
    pos_of_mul_pos_right q (sq_nonneg _)
  constructor
  · change 0 < wt (wave O) * wt (oldU O)
    norm_num [oldU,pad,wt,Complex.normSq_apply]
  · exact mul_pos (lt_trans (by norm_num : (0:ℝ) < 9997/10000) return_load.2.1) k

attribute [local irreducible] cutFlow reading next sample
theorem motion :
    cutFlow (field true 2) < 0 ∧ 0 < cutFlow (field true 3) ∧
    0 < actual true true - actual false true := by
  rw [second,third,link,link]
  simp only [Y,Z,Bool.and_true]
  have z : (0:ℝ) < 25259/10^9 := by norm_num
  exact ⟨same_start.1,same_start.2.1,z.trans same_start.2.2.1⟩

end Dent.WakeTest.Scale
