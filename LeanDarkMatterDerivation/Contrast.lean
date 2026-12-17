/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Impulse

noncomputable section
namespace Dent.Point
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

attribute [local irreducible] D u v jet Z E
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
theorem ao : A O = a := by change a*X O+Y O = _; simp [X,y_origin]
theorem away {i} (h : i ≠ O) : A i = Y i := by change a*X i+Y i = _; simp [X,h]

theorem thirdD (i) : D 3 i = (1+a)*D 2 i + 818/361*Y i +
    2*(Y i*(2*Y i-Z i) + X i*(2*X i-A i)) := by
  have r : N (D 2) i = 818/361*Y i := by
    simp only [N,Y,(second _).2.2,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [dep 1,T,r,(initial i).2.2.2.2.2,(initial i).2.2.1,(initial i).2.2.2.1,
    (second i).1,(second i).2.1,(third i).1,(third i).2]
  ring

theorem central3 : 6 < D 3 O ∧ D 3 O < 7 := by
  rw [thirdD,(second O).2.2,y_origin,ao]; norm_num [X,a]

theorem outer3 {i} (h : i ≠ O) :
    2*Y i ≤ D 3 i ∧ D 3 i < 3/100 := by
  rw [thirdD,(second i).2.2,show X i = 0 by simp [X,h]]
  obtain ⟨b,c⟩ := yb i
  obtain ⟨d,e⟩ := zb i
  constructor
  · nlinarith only [b,sq_nonneg (Y i),mul_le_mul_of_nonneg_left e b]
  · nlinarith only [c,mul_le_mul_of_nonneg_left c b,mul_nonneg b d]

theorem positive3 (i) : 0 ≤ D 3 i := by
  by_cases e : i = O
  · rw [e]; linarith [central3]
  linarith [(yb i).1,(outer3 e).1]

theorem avg3 (i) : 0 ≤ N (D 3) i ∧ N (D 3) i < 1/10 := by
  have g (j) : D 3 j ≤ 3/100+7*X j := by
    by_cases e : j = O
    · rw [e]; rw [show X O = 1 by simp [X]]; linarith only [central3]
    rw [show X j = 0 by simp [X,e]]; linarith only [outer3 e]
  have b : ∑ d, c19Weight d * D 3 (nb i d) ≤
      ∑ d, (c19Weight d * (3/100) + 7*(c19Weight d*X (nb i d))) := by
    apply Finset.sum_le_sum
    intro d _
    linarith only [mul_le_mul_of_nonneg_left (g (nb i d)) (weight_pos d).le]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,total_weight,← Finset.mul_sum] at b
  have e := (yb i).2
  unfold Y N at e
  unfold N
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun d _ =>
      mul_nonneg (weight_pos d).le (positive3 _))
  · linarith

theorem fourthD (i) : D 4 i = (1+a)*D 3 i + N (D 3) i - D 2 i +
    2*((Z i-X i)*(2*(Z i-X i)-E i+A i) + A i*(2*A i-Z i-a*A i)) := by
  rw [dep 2,T,(second i).1,(second i).2.1,(third i).1,(third i).2,
    (fourth i).1,(fourth i).2]
  ring

theorem central4 : 12 < D 4 O ∧ D 4 O < 16 := by
  rw [fourthD,(second O).2.2,ao,show X O = 1 by simp [X]]
  unfold a
  obtain ⟨b,c⟩ := zo
  obtain ⟨d,e⟩ := eo
  have r := mul_le_mul_of_nonneg_left e.le b.le
  have s := mul_le_mul_of_nonneg_left c.le b.le
  constructor <;> nlinarith only [central3,avg3 O,b,c,d,e,r,s,mul_nonneg b.le d,sq_nonneg (Z O)]

theorem outer4 {i} (h : i ≠ O) : 0 ≤ D 4 i ∧ D 4 i < 1/5 := by
  rw [fourthD,(second i).2.2,away h,show X i = 0 by simp [X,h]]
  have m : E i ≤ 4/361 := (eb i).2
  obtain ⟨b,c⟩ := yb i
  obtain ⟨d,e⟩ := zb i
  have f : Z i ≤ a*Y i + N Y i := by unfold Z T; exact le_rfl
  have g : 2*N Y i ≤ N (D 3) i := by
    have k (j) : 2*Y j ≤ D 3 j := by
      by_cases t : j = O
      · rw [t,y_origin]; linarith [central3]
      exact (outer3 t).1
    unfold N
    rw [mul_left_comm,Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro j _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (k _) (weight_pos j).le
  unfold a at f ⊢
  constructor
  · nlinarith only [(outer3 h).1,(avg3 i).1,g,f,b,mul_le_mul_of_nonneg_left m d,
      sq_nonneg (Z i),sq_nonneg (Y i)]
  · nlinarith only [(outer3 h).2,(avg3 i).2,mul_nonneg d (eb i).1,
      mul_le_mul_of_nonneg_left c b,mul_le_mul_of_nonneg_left e d,e,c]

end Dent.Point
