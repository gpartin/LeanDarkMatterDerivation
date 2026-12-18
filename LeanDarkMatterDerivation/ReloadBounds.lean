/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadProfile

noncomputable section
namespace Dent.Reload
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (EqualAt clip tick_eq inward)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.Ring.Return G

attribute [local irreducible] magnitude gapSum
theorem plusRange {n x o l u} (r : rangeAt n x o l u) (p : 0 ≤ l) :
    (l:ℝ) ≤ 400*gap n x o ∧ 360*gap n x o ≤ (u:ℝ) := by
  obtain ⟨a,b,c,f⟩ := r
  have pos : 0 ≤ (l:ℝ) := by exact_mod_cast p
  have z : 0 ≤ gap n x o := by
    by_contra! t
    nlinarith [mul_neg_of_neg_of_pos t (show 0 < magnitude false n x o + magnitude true n x o by linarith)]
  constructor <;> nlinarith

theorem smallRange {n x o} (r : rangeAt n x o (-9) 9) :
    -9 ≤ 360*gap n x o ∧ 360*gap n x o ≤ 9 := by
  obtain ⟨a,b,c,f⟩ := r
  norm_num at c f
  rcases le_total (gap n x o) 0 with t|t <;> constructor <;> nlinarith

theorem sideBounds {n x y l u} (a : bothN n x y l u) (pl : 21 ≤ l) :
    0 < side n x y ∧ 360*side n x y ≤ (u:ℝ)+48 := by
  obtain ⟨b,c,e,f⟩ := a
  have g := plusRange (translate b) (by omega)
  have j := plusRange (translate c) (by decide)
  have k := smallRange (translate e)
  have m := smallRange (translate f)
  have z : (21:ℝ) ≤ l := by exact_mod_cast pl
  norm_num at j
  unfold side gapSum
  constructor <;> linarith

theorem memory :
    0 < gap 0 0 false ∧ gap 0 0 false < gap 1 0 false ∧
    gap 0 0 false < gap 2 0 false ∧ gap 0 0 false < gap 3 0 false := by
  have a := plusRange (translate edge0.1.1) (by decide)
  have b := plusRange (translate edge1.1.1) (by decide)
  have c := plusRange (translate edge2.1.1) (by decide)
  have d := plusRange (translate edge3.1.1) (by decide)
  norm_num at a b c d
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem projected {n l u} (v : bothN n 0 1 l u ∧ bothN n (-1) (-2) l u)
    (p : 21 ≤ l) :
    0 < side n 0 1 ∧ 0 < side n (-1) (-2) ∧
    0 < projection n ∧ 360*projection n ≤ 456*((u:ℝ)+48) := by
  obtain ⟨a,b⟩ := sideBounds v.1 p
  obtain ⟨c,e⟩ := sideBounds v.2 p
  unfold projection
  exact ⟨a,c,by linarith,by linarith⟩

theorem exterior (n) (b : n ≤ 3) :
    0 < side n 0 1 ∧ 0 < side n (-1) (-2) ∧ 0 < projection n := by
  have ok {j l u} (v : bothN j 0 1 l u ∧ bothN j (-1) (-2) l u) (p : 21 ≤ l) :
      0 < side j 0 1 ∧ 0 < side j (-1) (-2) ∧ 0 < projection j := by
    obtain ⟨a,c,g,_⟩ := projected v p
    exact ⟨a,c,g⟩
  interval_cases n
  · exact ok edge0 (by decide)
  · exact ok edge1 (by decide)
  · exact ok edge2 (by decide)
  · exact ok edge3 (by decide)

theorem under (n) (b : n ≤ 2) : projection n < 190 := by
  interval_cases n
  · have z := (projected edge0 (by decide)).2.2.2; norm_num at z;linarith
  · have z := (projected edge1 (by decide)).2.2.2; norm_num at z;linarith
  · have z := (projected edge2 (by decide)).2.2.2; norm_num at z;linarith

end Dent.Reload
