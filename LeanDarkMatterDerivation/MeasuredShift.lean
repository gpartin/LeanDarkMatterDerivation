/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Net

import LeanDarkMatterDerivation.FlatTest

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Filter

/-- All C19 bonds crossing from x=0 to x=1, per site of the initial interface. -/
def cross (s : Duo) := ∑ j : C19Neighbor, if c19Coord 0 j = 1 then
  outflux h (probe s) O j else 0

private theorem cross_eq (s : Duo)
    (eq : ∀ i : Site, i 0 = 1 → area (probe s) i = area (probe s) (nb O 0)) :
    cross s = 3*outflux h (probe s) O 0 := by
  have part (j : C19Neighbor) :
      (if c19Coord 0 j = 1 then outflux h (probe s) O j else 0) =
      (if c19Coord 0 j = 1 then c19Weight j else 0) *
      (h^2*(2/361)*(star (area (probe s) (nb O 0))*area (probe s) O).im) := by
    split
    · rename_i e
      have b : nb O j 0 = 1 := by simp [nb,O,infiniteGeometry,e]
      rw [outflux,eq _ b];ring
    · ring
  have w : (∑ j : C19Neighbor, if c19Coord 0 j = 1 then c19Weight j else 0) = 6 := by
    norm_num [Fin.sum_univ_succ,c19Coord,c19Weight]
  simp only [cross,part,← Finset.sum_mul,w]
  rw [outflux,show c19Weight 0 = 2 from rfl];ring

attribute [local irreducible] outflux moved probe post

theorem inward_sign (t : ℝ) (p : 0 < t) (s : t ≤ 1) :
    cross (post exampleData t) < 0 ∧ 0 < cross (moved exampleData t) := by
  constructor
  · rw [cross_eq,face]
    · exact (into_sheet _ _ deeper p s).1
    · intro i hi
      rw [next_area]
      simp only [flat,hi,show nb O 0 0 = 1 from rfl]
  · rw [cross_eq]
    · exact mul_pos (by norm_num : (0:ℝ) < 3) (confirm t p s)
    · intro i hi
      rw [flat_pair _ _ i (.inr hi),flat_pair _ _ (nb O 0) (.inr rfl),hi,show nb O 0 0 = 1 from rfl]

/-- Displacement in plane spacings. This function extends to the zero-probe limit. -/
def drift (d : ProfileData) (t : ℝ) :=
  (k*h^2*depth d.a d.b t*depth d.b d.a t*contrast d +
    k^3*t^2*d.a*d.b*(d.b^2-d.a^2))/2

theorem displacement (d : ProfileData) (t : ℝ) (ht : 0 < t) :
    1/2 - moment d t / (2*t^2) = drift d t := by
  rw [(account d t).2.2,central_flux,flanks]
  unfold drift
  field_simp
  ring

theorem small_signal : ∀ᶠ t in 𝓝 (0:ℝ),
    1/1000 < drift exampleData t ∧ drift exampleData t < 11/10000 := by
  have lim : Continuous (drift exampleData) := by unfold drift depth;fun_prop
  have e : drift exampleData 0 ∈ Set.Ioo (1/1000) (11/10000) := by
    rw [Set.mem_Ioo]
    norm_num [drift,depth,k,h,contrast,exampleData,fill,inner,lift]
  exact lim.continuousAt.eventually (isOpen_Ioo.mem_nhds e)

end Dent.Sheets
