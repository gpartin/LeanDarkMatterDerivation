/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CompactLoading

noncomputable section
namespace Dent.Compact
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Dent.Late (inside inc outer)

def sample (n : ℕ) (x : ℤ) : ℂ :=
  (lines prior launch n).c x * (lines prior launch n).u x

theorem external (k : ℕ) (e : Pattern) (n : ℕ) (hk : 2+n ≤ k) :
    inward (trial k e n) R =
    -(6*h^2*(2/361)*(star (sample n 2)*sample n 1).im) := by
  have hi : inside 1 R := outer (show inside 0 O from by intro a;simp [O]) 0
  have see (i) (b : inside 2 i) :
      area (probe (trial k e n)) i = sample n (i 0) := by
    have z := core k e prior launch n hk b
    simp only [area,probe,trial,z.2.1,z.2.2];rfl
  have part (j : C19Neighbor) :
      (if c19Coord 0 j = 1 then outflux h (probe (trial k e n)) R j else 0) =
      (if c19Coord 0 j = 1 then c19Weight j else 0) *
      (h^2*(2/361)*(star (sample n 2)*sample n 1).im) := by
    split
    · rename_i hj
      have b : nb R j 0 = 2 := by
        change 1 + c19Coord 0 j = (2:ℤ)
        omega
      rw [outflux,see _ (outer hi j),see _ (inc hi (by decide)),b,show R 0 = 1 by rfl]
      ring
    · ring
  have w : (∑ j : C19Neighbor, if c19Coord 0 j = 1 then c19Weight j else 0) = 6 := by
    norm_num [Fin.sum_univ_succ,c19Coord,c19Weight]
  simp only [inward,part,← Finset.sum_mul,w]
  ring

def second := lines prior launch 2

theorem boundary_data :
    second.p 0 = 320/361 ∧ second.p 1 = 8/361 ∧ second.p 2 = 0 ∧ second.p 3 = 0 ∧
    second.u 0 = 12/361 ∧ second.u 1 = 348/361+I ∧ second.u 2 = 348/361+I ∧
    second.u 3 = 12/361 ∧ second.c 0 = innerC ∧ second.c 1 = outerC ∧
    second.c 2 = outerC ∧ second.c 3 = 19 := by
  norm_num [second,lines,update,prior,launch,kickP,kickU,kickC,h,spot,pair,plain,axial,
    wt,Complex.normSq_apply,innerC,outerC]
  ring

set_option maxHeartbeats 2400000 in
theorem direction : 0 < (star (sample 3 2)*sample 3 1).im := by
  change 0 < (star ((update launch second).c 2 * (update launch second).u 2) *
    ((update launch second).c 1 * (update launch second).u 1)).im
  obtain ⟨p,q,r,s,a,b,c,d,g,j,l,m⟩ := boundary_data
  norm_num [update,kickU,kickC,plain,axial,launch,pair,p,q,r,s,a,b,c,d,g,j,l,m,
    Complex.star_def,map_ofNat,Complex.mul_re,Complex.mul_im,wt,Complex.normSq_apply,h,innerC,outerC]

theorem early (k : ℕ) (e : Pattern) (hk : 5 ≤ k) :
    inward (trial k e 1) R = 0 ∧ inward (trial k e 2) R = 0 ∧ inward (trial k e 3) R < 0 := by
  rw [external _ _ _ (by omega : 2+1 ≤ k),external _ _ _ (by omega : 2+2 ≤ k),
    external _ _ _ (by omega : 2+3 ≤ k)]
  have eq : sample 2 2 = sample 2 1 := by
    obtain ⟨_,_,_,_,_,b,c,_,_,j,l,_⟩ := boundary_data
    change second.c 2 * second.u 2 = second.c 1 * second.u 1
    rw [b,c,j,l]
  refine ⟨?_,?_,neg_neg_of_pos (mul_pos (by norm_num [h]) direction)⟩
  · norm_num [sample,lines,launch,pair]
  · rw [eq,sq,Complex.ofReal_im,mul_zero,neg_zero]

end Dent.Compact
