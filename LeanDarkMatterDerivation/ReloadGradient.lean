/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadOutside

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

attribute [local irreducible] point base lineAt magnitude
theorem fall {n x y o} (a : outsideN n x y o 200 100) (b : sideN n x o (-9) 9) :
    0 < gap n x o ∧ gap n y o < gap n x o := by
  have p : 0 < (base (n+1):ℝ)^2 := by have := positive (n+1);positivity
  have eq (i) : (delta n i o:ℝ) = (base (n+1):ℝ)^2 *
      (gap n i o * (magnitude false n i o + magnitude true n i o)) := by
    let g := fun s => if o then (point s n).b i else (point s n).a i
    have e (s) : ((g s).mag:ℝ) = (base (n+1):ℝ)^2 * magnitude s n i o ^2 := by
      have z : (g s).val = (base (n+1):ℂ)*coord s n i o := by
        cases o
        · exact (point_ok s n).a i
        · exact (point_ok s n).b i
      rw [WakeTest.Budget.norm_enc z,magnitude,wt,Real.sq_sqrt (Complex.normSq_nonneg _)]
    change (((g false).mag-(g true).mag:ℤ):ℝ) = _
    rw [Int.cast_sub,e,e,gap];ring
  have c : 200*(base (n+1):ℝ)^2 ≤ 10000*(delta n x o:ℝ) := by exact_mod_cast a.1
  have e : 10000*(delta n y o:ℝ) ≤ 100*(base (n+1):ℝ)^2 := by exact_mod_cast a.2.1
  rw [eq] at c e
  have l : 200 ≤ 10000*(gap n x o * (magnitude false n x o + magnitude true n x o)) := by
    apply (mul_le_mul_iff_left₀ p).mp;linarith only [c]
  have u : 10000*(gap n y o * (magnitude false n y o + magnitude true n y o)) ≤ 100 := by
    apply (mul_le_mul_iff_left₀ p).mp;linarith only [e]
  obtain ⟨m,v,_⟩ := translate b
  obtain ⟨k,w,_⟩ := translate a.2.2
  have z : 0 < gap n x o := by
    by_contra! r
    nlinarith [mul_nonpos_of_nonpos_of_nonneg r (show 0 ≤ magnitude false n x o + magnitude true n x o by linarith)]
  refine ⟨z,?_⟩
  by_contra! r
  have t := z.trans_le r
  nlinarith

theorem outside (n) (l : 1 ≤ n) (u : n ≤ 3) :
    ∀ o, (0 < gap n 1 o ∧ gap n 2 o < gap n 1 o) ∧
      (0 < gap n (-2) o ∧ gap n (-3) o < gap n (-2) o) := by
  have pair {j x y z a b} (v : bothN j x y a b) (t : farN j y z) :
      ∀ o, 0 < gap j y o ∧ gap j z o < gap j y o := by
    intro o;cases o
    · exact fall t.1 v.2.2.1
    · exact fall t.2 v.2.2.2
  intro o
  interval_cases n
  · exact ⟨pair edge1.1 outer1.1 o,pair edge1.2 outer1.2 o⟩
  · exact ⟨pair edge2.1 outer2.1 o,pair edge2.2 outer2.2 o⟩
  · exact ⟨pair edge3.1 outer3.1 o,pair edge3.2 outer3.2 o⟩

theorem carrier_free_at_return (x : ℤ) (a : x ≠ 0) (b : x ≠ -1) :
    (lineAt true 1).p x = 0 := by
  unfold lineAt
  change (back true).p x = _
  rw [restored];simp [cloud,a,b]

end Dent.Reload
