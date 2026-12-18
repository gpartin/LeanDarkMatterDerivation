/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowMeter

import LeanDarkMatterDerivation.RowBounds

noncomputable section
namespace Dent.Rows
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (Pattern standing travel EqualAt clip tick_eq record inward bond_same)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

open Dent.Ring.Return G

theorem positive (n : ℕ) : 0 < base n := by
  induction n with
  | zero => exact Int.zero_lt_one
  | succ n g => rw [base,denominator]; positivity

theorem at_ok {e : Mode} {k : ℤ} (eq : e.k = k) (s n) :
    Rep (base n) (atN s k n) (track e s (n+1)) := by
  rw [track,eq];exact (certificate s k n).2

theorem mark_ok {e : Mode} {k : ℤ} (eq : e.k = k) (s n x) :
    (mark s k n x).val = (base n:ℂ)^2 * sample e s (n+1) x := by
  have m := at_ok eq s n
  rw [mark,times,m.b x,m.u x,sample];ring

def factor (n) := (361:ℝ)^2*(base n:ℝ)^4
theorem pos (n) : 0 < factor n := by
  have := positive n
  unfold factor;positivity

attribute [local irreducible] sample meter mark signed track base
theorem scaled {e : Mode} {k : ℤ} (eq : e.k = k) (d s n) (b : 2+(n+1) ≤ d) :
    factor n * meter d e s (n+1) = 8*(signed s k n:ℝ) := by
  have p : (signed s k n:ℝ) =
      -((mark s k n 2).bar.mul (mark s k n 1)).val.im := by
    unfold signed val;simp
  rw [cut _ _ _ _ b,p,times,barred,mark_ok eq,mark_ok eq,imag_scaled]
  unfold factor h
  ring

theorem depth_ok {e : Mode} {k : ℤ} (eq : e.k = k) (d s n) (b : 1+(n+1) ≤ d) :
    (depth s k n:ℝ) = (base n:ℝ)^2 * (361*clock (run d e s (n+1)) sensor ^2) := by
  have t : (run d e s (n+1)).c sensor = (track e s (n+1)).b 1 := by
    rw [run,(core d e old (start s) (n+1) b here).2.2]
    unfold track
    rfl
  have a := WakeTest.Budget.norm_enc ((at_ok eq s n).b 1)
  change _ = _ * (361 * (Real.sqrt (density (cz _))/19)^2)
  rw [t,den_c,div_pow,wt,Real.sq_sqrt (Complex.normSq_nonneg _)]
  unfold depth;rw [a,wt];ring

end Dent.Rows
