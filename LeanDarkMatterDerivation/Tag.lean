/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Contrast

noncomputable section
namespace Dent.Point
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

attribute [local irreducible] D Z E Y u v jet
set_option maxHeartbeats 500000

def q0 (n : ℕ) (i : Site) := u n i*v (n+1) i - v n i*u (n+1) i

theorem node2 (i : Site) (h : i ≠ O) : q0 2 i = Y i ^ 2 := by
  rw [q0,(second i).1,(second i).2.1,(third i).2,away h,show X i = 0 by simp [X,h]]
  ring

theorem node1 : q0 1 O = 1 := by
  rw [q0,(initial O).2.2.1,(initial O).2.2.2.1,(second O).2.1]; simp [X]

theorem center2 : 99/100 < q0 2 O ∧ q0 2 O < 1 := by
  rw [q0,(second O).1,(second O).2.1,y_origin,(third O).1,show X O = 1 by simp [X]]
  constructor <;> linarith only [zo]

theorem center3 : 99/100 < q0 3 O := by
  rw [q0,(third O).1,(third O).2,(fourth O).1,(fourth O).2,y_origin,ao,
    show X O = 1 by simp [X]]
  unfold a
  nlinarith only [zo,eo,sq_nonneg (Z O)]

theorem small_avg {f : RField} (b : ∀ d, |f (nb O d)| ≤ 1/40) :
    |N f O| ≤ 1/300 := by
  rw [N,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2/361)]
  have e := Finset.abs_sum_le_sum_abs (fun d => c19Weight d * f (nb O d)) Finset.univ
  have c : ∑ d, |c19Weight d * f (nb O d)| ≤ ∑ d, c19Weight d * (1/40) := by
    apply Finset.sum_le_sum
    intro d _
    rw [abs_mul,abs_of_pos (weight_pos d)]
    exact mul_le_mul_of_nonneg_left (b d) (weight_pos d).le
  rw [← Finset.sum_mul,total_weight] at c
  linarith only [e,c]

theorem center4 : 98/100 < q0 4 O := by
  have b : |N (u 4) O| ≤ 1/300 := by
    apply small_avg
    intro d
    rw [(fourth _).1,away (face0 d)]
    exact abs_le.mpr (by constructor <;> linarith only [yb (nb O d),eb (nb O d)])
  have c : |N (v 4) O| ≤ 1/300 := by
    apply small_avg
    intro d
    rw [(fourth _).2,away (face0 d),show X (nb O d) = 0 by simp [X,face0]]
    unfold a
    exact abs_le.mpr (by constructor <;> linarith only [yb (nb O d),zb (nb O d)])
  have x : |u 4 O| ≤ 1 := by
    rw [(fourth O).1,ao,y_origin]; unfold a
    exact abs_le.mpr (by constructor <;> linarith only [eo])
  have y : |v 4 O| ≤ 1 := by
    rw [(fourth O).2,ao,show X O = 1 by simp [X]]; unfold a
    exact abs_le.mpr (by constructor <;> linarith only [zo])
  have e : q0 4 O = q0 3 O + u 4 O * N (v 4) O - v 4 O * N (u 4) O := by
    rw [q0,q0,(uv 3 O).1,(uv 3 O).2,T,T]; ring
  have f := mul_le_mul x c (abs_nonneg _) (by norm_num)
  have g := mul_le_mul y b (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at f g
  linarith only [e,center3,(abs_le.mp f).1,(abs_le.mp g).2]

/-- A charge tag bounds both-layer material loading even at an amplitude node. -/
theorem load_floor (x y : Slice) (i : Site) : 38*charge x y i ≤ load x y i := by
  simp only [load,charge,wt,Complex.normSq_apply,Complex.mul_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,h]
  norm_num
  nlinarith only [sq_nonneg ((x.p i).re - 19*((y.p i).im-(x.p i).im)),
    sq_nonneg ((x.p i).im + 19*((y.p i).re-(x.p i).re))]

end Dent.Point
