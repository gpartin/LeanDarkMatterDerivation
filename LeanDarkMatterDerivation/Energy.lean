/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Memory
import LeanDarkMatterDerivation.Bath

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate

open Stage2 (nativeEnergy)

def energy (x y : Slice) (i : Site) := nativeEnergy (native x) (native y) i

theorem energy_split (x y : Slice) (i : Site) : energy x y i =
    (wt (y.p i - x.p i) + wt (y.c i - x.c i))/(2*(1/19:ℝ)^2) +
    ((wt (x.c i)-361)^6/(4*19^8) + wt (x.c i)*wt (x.p i)/2 + wt (x.p i)^2/4) +
    ∑ d, (c19Weight d/722 * wt (area x i - area x (nb i d)) +
      c19Weight d/2 * wt (x.c (nb i d) - x.c i)) := by
  have pd (u v : ℂ) : density (difference (px u) (px v)) = wt (v-u) := by
    simp [density,difference,px,Fin.sum_univ_succ,wt]
  have cd (u v : ℂ) : density (difference (cz u) (cz v)) = wt (v-u) := by
    simp [density,difference,cz,Fin.sum_univ_succ,wt]
  have wd (u v r s : ℂ) :
      density (difference (wedge (cz u) (px v)) (wedge (cz r) (px s))) = wt (u*v-r*s) := by
    simp [density,difference,cz,px,wedge,Fin.sum_univ_succ,wt,sub_eq_add_neg,add_comm]
  norm_num [energy,nativeEnergy,native,Stage1.onsite,Stage1.bond,pd,cd,wd,
    V37Substrate.chi0,V37Substrate.radialWell,area,nb]

def links (y : Slice) (i : Site) := ∑ d, c19Weight d / 722 * wt (area y (nb i d))

theorem weight_pos (d : C19Neighbor) : 0 < c19Weight d := by
  unfold c19Weight; split <;> norm_num

theorem energy_ge (y z : Slice) (i : Site) (hy : y.p i = 0) :
    links y i ≤ energy y z i := by
  rw [energy_split]
  apply le_add_of_nonneg_of_le
  · simp only [hy,wt, Complex.normSq_zero]
    have h1 := Complex.normSq_nonneg (z.p i - 0)
    have h2 := Complex.normSq_nonneg (z.c i - y.c i)
    have h3 := Complex.normSq_nonneg (y.c i)
    positivity
  apply Finset.sum_le_sum
  intro d _
  have e : area y i = 0 := by simp [area,hy]
  rw [e,zero_sub]
  simp only [wt,Complex.normSq_neg]
  exact le_add_of_nonneg_right (mul_nonneg (by have := weight_pos d; positivity)
    (Complex.normSq_nonneg _))

def net (y : Slice) (i : Site) :=
  ∑ d, (c19Weight d : ℂ) * area y (nb i d)

theorem before_energy (x : Slice) (hx : Pulse x) :
    energy now (step h x now) O < 375 := by
  have ep : (step h x now).p O = 0 := by simpa only [packet,run] using (common x hx).empty
  have ec : (step h x now).c O = dent := by
    rw [← dent_O 0]; simp only [released,step,hx.initial,launch]
  have ea (d : C19Neighbor) :
      c19Weight d/722 * wt (area now O - area now (nb O d)) +
        c19Weight d/2 * wt (now.c (nb O d) - now.c O) =
      c19Weight d/2 + if d = 0 then 1 else 0 := by
    by_cases hd : d = 0
    · subst d
      change c19Weight 0/722 * wt (area now O - area now R) +
        c19Weight 0/2 * wt (now.c R - now.c O) = _
      norm_num [c19Weight,area,now,wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    norm_num [area,now,wave,face0,faceR,hd,wt,Complex.normSq_apply]
    ring
  rw [energy_split,ep,ec]
  simp only [ea,Finset.sum_add_distrib,← Finset.sum_div,total_weight]
  norm_num [now,wt,Complex.normSq_apply,dent]

end Dent
