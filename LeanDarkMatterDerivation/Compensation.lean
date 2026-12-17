/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Decoder

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Only the central clock differs on the release layer. The apparent density
in its neighbors has the opposite sign, with the reverse C19 weights. -/
theorem rim (q s : ℝ) (d : C19Neighbor) :
    decode (observed q s) (nb O d) =
      -(c19Weight d/24)*decode (observed q s) O := by
  have rev : c19Weight (c19Reverse d) = c19Weight d := LeanDirac.c19_reverse_weight d
  have back : nb (nb O d) (c19Reverse d) = O := infiniteGeometry.neighbor_reverse O d
  have z (k : C19Neighbor) (hk : k ≠ c19Reverse d) :
      observed q s (nb (nb O d) k) = 0 :=
    ordinary _ _ _ (fun e => hk (Point.nb_unique _ (e.trans back.symm)))
  rw [central]
  unfold decode FlatClock.L radialLaplacian
  simp only [← show nb = infiniteGeometry.neighbor from rfl,ordinary _ _ _ (face0 d)]
  rw [Finset.sum_eq_single_of_mem (c19Reverse d) (Finset.mem_univ _) (by
    intro k _ hk; rw [z k hk]; ring),back,read,normalizedWeight,rev,show mark O s = s by simp [mark]]
  ring

theorem sum_zero (q s : ℝ) :
    decode (observed q s) O + ∑ d, decode (observed q s) (nb O d) = 0 := by
  simp only [rim,← Finset.sum_mul,Finset.sum_neg_distrib,← Finset.sum_div,total_weight]
  ring

theorem no_tail (q s : ℝ) (i : Dent.Site) (hi : i ≠ O) (h : ∀ d, nb i d ≠ O) :
    decode (observed q s) i = 0 := by
  have z (d) := ordinary q s _ (h d)
  simp [decode,FlatClock.L,radialLaplacian,ordinary q s i hi,← show nb = infiniteGeometry.neighbor from rfl,z]

theorem same_clocks (q s) : observed (-q) s = observed q s := by
  funext i
  simp only [read,shift,neg_sq]

theorem quiet (q) : decode (observed q 0) O = 0 := by
  simp [central,shift0,ratio]

end Dent.Inference
