/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.WakeSupport
import LeanDarkMatterDerivation.WakeValues

noncomputable section
namespace Dent.WakeTest
open Dent.Ring.Return
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


def exactOn (r : ℤ) (g : Site → G) (x : Duo) :=
  ∀ i : Site, i 0 ≤ 0 → (g i).val = (r:ℂ)^2 * area (probe x) i

variable {r : ℤ} {g : Site → G} {x : Duo}

theorem edge_scale (a : exactOn r g x) (y z : ℤ) (j : C19Neighbor) (v : c19Coord 0 j = -1) :
    (factorD r:ℝ)*edge x (pt y z) j = c19Weight j*(Ring.Plane.pair g (pt y z) j:ℝ) := by
  let i := pt y z
  have l : i 0 ≤ 0 := by simp [i,pt]
  have m : (nb i j) 0 ≤ 0 := by
    change i 0 + c19Coord 0 j ≤ 0
    omega
  have q : (((g (nb i j)).bar.mul (g i)).y:ℝ) =
      (r:ℝ)^4 * (star (area (probe x) (nb i j))*area (probe x) i).im := by
    change (((g (nb i j)).bar.mul (g i)).val).im = _
    rw [times,barred,a _ m,a _ l,imag_scaled]
  unfold factorD edge outflux h Ring.Plane.pair
  push_cast
  rw [q]
  unfold i;ring

theorem chan_scale (a : exactOn r g x) (y z : ℤ) :
    (factorD r:ℝ)*channel x y z = (atCut g y z:ℝ) := by
  rw [branches]
  simp only [mul_add,edge_scale a y z 1 (by decide),edge_scale a y z 6 (by decide),
    edge_scale a y z 7 (by decide),edge_scale a y z 10 (by decide),edge_scale a y z 11 (by decide),
    show c19Weight 1 = 2 from rfl,show c19Weight 6 = 1 from rfl,show c19Weight 7 = 1 from rfl,
    show c19Weight 10 = 1 from rfl,show c19Weight 11 = 1 from rfl,one_mul]
  unfold atCut pt
  push_cast
  rfl

theorem triples (f : ℤ → ℤ) :
    (∑ j ∈ block, (f j:ℝ)) = (three f:ℝ) := by
  rw [show block = {-1,0,1} by decide]
  norm_num [Finset.sum_insert,three]
  ring

theorem combine (a : exactOn r g x) (b : confines x) :
    (factorD r:ℝ)*cutFlow x = (net g:ℝ) := by
  rw [finite_cut x b]
  simp only [Finset.mul_sum,chan_scale a,triples]
  rfl

theorem early_scale (s l k : Bool) :
    (factorD d:ℝ)*cutFlow (sample s l k) = (earlyN s l k:ℝ) := by
  refine combine (r := d) (g := areaN s l k) ?_ (small s l k)
  intro i _
  rw [area_ok s l k i,Int.cast_pow]

theorem late_scale (s l k : Bool) :
    (factorD e:ℝ)*cutFlow (next s l k) = (laterN s l k:ℝ) :=
  combine (advanced_ok s l k) (small_next s l k)

end Dent.WakeTest
