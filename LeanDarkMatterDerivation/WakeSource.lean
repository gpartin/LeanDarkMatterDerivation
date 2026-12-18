/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReturnReadout

noncomputable section
namespace Dent.WakeTest
open Dent.Ring.Return
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


def W := nb O 1
def pad (i : Site) : ℂ := if i = O ∨ i = W then 1 else 0
def oldU (i : Site) := -I * pad i

theorem wo : W ≠ O := face0 1
theorem wr : W ≠ R := by exact fun g => (by decide : (1 : C19Neighbor) ≠ 0) ((faceR 1).mp g)

theorem back (j) : nb W j = O ↔ j = 0 := by
  have z : ∀ j, nb W j = O ↔ j = 0 := by decide
  exact z j

theorem lap_pad (i) (q : i = O ∨ i = W) : lap pad i = 22 := by
  rcases q with h|h
  · subst i
    have a : ∀ j, nb O j = W ↔ j = 1 := by decide
    rw [mean_lap]
    simp [pad,face0,a,c19Weight]
    norm_num
  · subst i
    have a : ∀ j, nb W j ≠ W := by decide
    rw [mean_lap]
    simp [pad,a,back,c19Weight]
    norm_num

theorem gone (i : Site) (hx : i 0 ≤ 0) : (released 0).p i = 0 := by
  by_cases o : i = O
  · rw [o,source_empty]
  have r : i ≠ R := by intro q;rw [q] at hx;exact (by decide : ¬ R 0 ≤ 0) hx
  by_cases m : i ∈ shell
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp m
    have n : j ≠ 0 := by intro e;rw [e] at hj;exact r hj.symm
    rw [← hj];exact (release_other 0 j n).1
  have nearR : ∀ j, (nb R j) 0 ≤ 0 → nb R j = O ∨ ∃ k, nb R j = nb O k := by decide
  have z (j) : wave (nb i j) = 0 := by
    have g (a) (e : nb i j = a) : nb a (c19Reverse j) = i := by
      rw [← e];exact infiniteGeometry.neighbor_reverse i j
    have l : nb i j ≠ O := fun e => m (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,g _ e⟩)
    have u : nb i j ≠ R := by
      intro e
      have h := g _ e
      have a := nearR _ (h.symm ▸ hx)
      rw [h] at a
      rcases a with a|⟨k,hk⟩
      · exact o a
      · exact m (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk.symm⟩)
    simp [wave,l,u]
  rw [release_p,mean_lap]
  simp only [z,mul_zero,Finset.sum_const_zero]
  simp [wave,o,r,launch,m]

theorem profile (i) : (released 0).c i =
    if i = O then dent else if i = R then star dent else 19 := by
  by_cases o : i = O
  · simp [o,dent_O]
  by_cases r : i = R
  · simp [r,R_ne,dent_R]
  rw [release_c];simp [wave,o,r,wt]

theorem probeLoad (i : Site) :
    (h:ℂ)^2*((wt (oldU i):ℂ)*19 + 2/361*star (oldU i)*
      lap (fun j => 19 * oldU j) i) = 405/6859*pad i := by
  have l : lap (fun j => 19 * oldU j) i = (19*(-I))*lap pad i := by
    simp only [oldU,← mul_assoc];exact Ring.lap_scale _ _ i
  rw [l]
  by_cases q : i = O ∨ i = W
  · rw [lap_pad _ q]
    norm_num [oldU,pad,q,wt,Complex.star_def,h];ring_nf;rw [Complex.I_sq];norm_num
  · simp [oldU,pad,q,wt]

end Dent.WakeTest
