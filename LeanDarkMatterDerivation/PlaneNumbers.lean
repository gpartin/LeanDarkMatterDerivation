/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.PlaneData

noncomputable section
namespace Dent.Ring.Plane
open Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G

/-- Split at x = 0 to bound memory during exact kernel reduction. -/
def westPart (g : Site → G) :=
  seven (column g (-3)) + seven (column g (-2)) + seven (column g (-1))
def eastPart (g : Site → G) :=
  seven (column g 0) + seven (column g 1) + seven (column g 2) + seven (column g 3)

/-- Integers below are enclosures, never inputs to the fields.
The width of five last-place units covers four rounded row estimates.
Both strict inequalities are independently checked on the exact sum. -/
def confirms (r s v : ℤ) : Prop :=
  (v-5)*(361^2*r^4) < s*10^26 ∧ s*10^26 < (v+5)*(361^2*r^4)

instance (r s v : ℤ) : Decidable (confirms r s v) := by unfold confirms; infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 28000000

theorem spin3W :
    confirms e (westPart (B₃ spin)) (16342277166319546123712) := by
  decide +kernel

theorem spin3E :
    confirms e (eastPart (B₃ spin)) (-16340763181218605213337) := by
  decide +kernel

theorem one3W :
    confirms e (westPart (B₃ one)) (16342277166319547817763) := by
  decide +kernel

theorem one3E :
    confirms e (eastPart (B₃ one)) (-16340763181218603519286) := by
  decide +kernel

theorem spin4W :
    confirms f (westPart (B₄ spin)) (16561068717829304698280) := by
  decide +kernel

theorem spin4E :
    confirms f (eastPart (B₄ spin)) (-16392218398471117254342) := by
  decide +kernel

theorem one4W :
    confirms f (westPart (B₄ one)) (16561068717829610184930) := by
  decide +kernel

theorem one4E :
    confirms f (eastPart (B₄ one)) (-16392218398471074156079) := by
  decide +kernel

end Dent.Ring.Plane
