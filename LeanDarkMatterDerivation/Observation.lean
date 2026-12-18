/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.MaterialClock

noncomputable section
namespace Dent.WakeTest.Budget
open Dent.Ring.Return
open Dent.Sheets hiding field
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G

open Dent.WakeTest.Memory
open Ring.Plane (share share_id)
open Inference.Region (ball enclosed gather)
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2


/-- The same C19 static inverse applied to intensity records. -/
def reconstruct (a b c : Record) (n : ℕ) : Field :=
  if n = 2 then at2 a else if n = 3 then at3 a b else at4 a b c

def localRead (s n i) := ‖reconstruct (data s 1) (data s 2) (data s 3) n i‖ / 19

def observer (n : ℕ) :=
  enclosed ball (fun i => (1 - localRead true n i / (χref/19)) -
    (1 - localRead false n i / (χref/19)))

attribute [local irreducible] data field at2 at3 at4
theorem read_eq (s n i) (l : 2 ≤ n) (u : n ≤ 4) :
    localRead s n i = clock (field s n) i := by
  have z : reconstruct (data s 1) (data s 2) (data s 3) n = (field s n).c := by
    interval_cases n
    · exact (recover s).1
    · exact (recover s).2.1
    · exact (recover s).2.2
  rw [localRead,z]
  change _ = Real.sqrt (density (cz ((field s n).c i))) / 19
  rw [den_c,wt,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem report_eq (n) (l : 2 ≤ n) (u : n ≤ 4) : observer n = report n := by
  simp only [observer,fun s i => read_eq s n i l u]
  rfl

/-- The experiment is off the static calibration background even before launch. -/
theorem calibration_mismatch (s i) :
    clock (field s 0) i = 1 ∧ χref/19 < clock (field s 0) i := by
  have c : clock (field s 0) i = 1 := by
    change Real.sqrt (density (cz ((field s 0).c i))) / 19 = 1
    rw [den_c,(initialC s i).1]
    norm_num [wt,Complex.normSq_apply,show Real.sqrt 361 = 19 by
      rw [show (361:ℝ) = 19^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  rw [c];norm_num

end Dent.WakeTest.Budget
