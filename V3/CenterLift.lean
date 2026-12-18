import CenterRows
import LeanDarkMatterDerivation.CompactMeter
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

namespace Center
open Dent Dent.Late Filter Topology

def newsupportBox : Finset Site := Dent.Compact.enclosure 40
def newstart (a : Col) : Slice :=
  ⟨fun i => if inside 40 i then ⟨line a.u i,line a.v i⟩ else 0, fun _ => 0⟩
def series (n : ℕ) (t : ℝ) := solution (newstart (dataAt 0)) (newstart (dataAt 1)) t n
def track (t : ℝ) (n : ℕ) := encode t (series n t)

theorem newnative_path (t) : Stage1.FreelyEvolves h (fun n => native (track t n)) := by
  simpa only [exact_solution,track,series] using Dent.free h (encode t (newstart (dataAt 0))) (encode t (newstart (dataAt 1)))

theorem newupdate (t n) : track t (n+2) = step h (track t n) (track t (n+1)) := by
  simp only [track,series,solution,commute]

theorem newbaseline (t) (i : Site) : (track t 0).c i = 19 ∧ (track t 1).c i = 19 := by
  simp [track,series,solution,newstart,encode,radius]

theorem newoutside (t) {i : Site} (hi : i ∉ newsupportBox) :
    (track t 0).p i = 0 ∧ (track t 1).p i = 0 := by
  rw [newsupportBox, Dent.Compact.mem_box] at hi
  simp [track,series,solution,newstart,encode,hi]

theorem newbegins {a : Col} (n : ℕ) (e : ∀ j k, a.f j k = 0) : holds (newstart a) n 40 a := by
  intro i hi
  simp [newstart,hi,pairs,e]

theorem newcertify {n r x y z} (c : certificate n x y z)
    (u : holds (series n 0) n r x) (v : holds (series (n+1) 0) (n+1) (r+1) y) :
    holds (series (n+2) 0) (n+2) r z := by
  have b := lift u v c.1 c.2.1 c.2.2
  simpa only [series,solution] using b

/-- The first two layers share the support box. Each subsequent step
uses one more shell, so the certified interior shrinks by one. -/
theorem certifiedHistory (n : ℕ) (hn : n ≤ 37) :
    holds (series n 0) n (min 40 (41 - n)) (dataAt n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [show min 40 (41 - 0 : ℕ) = 40 by decide]
    simpa only [series, solution] using
      (newbegins (a := dataAt 0) 0 (by decide +kernel))
  | one =>
    rw [show min 40 (41 - 1 : ℕ) = 40 by decide]
    simpa only [series, solution] using
      (newbegins (a := dataAt 1) 1 (by decide +kernel))
  | more n prev curr =>
    apply newcertify (checkedSteps ⟨n, by omega⟩)
    · exact less (prev (by omega)) (by omega)
    · exact less (curr (by omega)) (by omega)

end Center
end Delay
end DentOptics
