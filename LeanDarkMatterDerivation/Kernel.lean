/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Front

noncomputable section
namespace Dent.Point
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

abbrev RField := Site → ℝ
def N (f : RField) (i : Site) := 2/361 * ∑ d, c19Weight d * f (nb i d)
def T (f : RField) (i : Site) := a*f i + N f i
def X (i : Site) : ℝ := if i = O then 1 else 0
def Y := N X
def Z := T Y
def A := T X
def E := T Z

theorem nb_unique (i : Site) : Function.Injective (nb i) := by
  have k : ∀ d e : C19Neighbor, (∀ j, c19Coord j d = c19Coord j e) → d = e := by decide
  intro d e h
  apply k
  intro j
  have u := congrFun h j
  change i j + c19Coord j d = i j + c19Coord j e at u
  exact add_left_cancel u

theorem Nbounds {f : RField} {i : Site} {b : ℝ}
    (hb : ∀ d, 0 ≤ f (nb i d) ∧ f (nb i d) ≤ b) :
    0 ≤ N f i ∧ N f i ≤ 48/361 * b := by
  unfold N
  constructor
  · apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun d _ => mul_nonneg (weight_pos d).le (hb d).1
  · have k : ∑ d, c19Weight d*f (nb i d) ≤ ∑ d, c19Weight d*b :=
      Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hb d).2 (weight_pos d).le
    rw [← Finset.sum_mul,total_weight] at k
    linarith

theorem Nmass (f : RField) (i : Site) (d : C19Neighbor) (hf : ∀ j, 0 ≤ f j) :
    2/361*c19Weight d*f (nb i d) ≤ N f i := by
  rw [N,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun k => c19Weight k*f (nb i k)) (fun k _ => mul_nonneg (weight_pos k).le (hf _))
    (Finset.mem_univ d)) (by norm_num)

theorem y_at (i : Site) (d : C19Neighbor) (h : nb i d = O) :
    Y i = 2/361*c19Weight d := by
  unfold Y N
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _) (by
    intro j _ hj
    have z : nb i j ≠ O := fun e => hj (nb_unique i (e.trans h.symm))
    simp [X,z])]
  simp [X,h]

theorem y_origin : Y O = 0 := by simp [Y,N,X,face0]
theorem y_near (d : C19Neighbor) : Y (nb O d) = 2/361*c19Weight d := by
  have k : c19Weight (c19Reverse d) = c19Weight d := LeanDirac.c19_reverse_weight d
  rw [y_at _ (c19Reverse d) (by unfold nb; rw [infiniteGeometry.neighbor_reverse]),k]

theorem y_cases (i) : Y i = 0 ∨ (2/361 ≤ Y i ∧ Y i ≤ 4/361) := by
  by_cases e : ∃ d, nb i d = O
  · obtain ⟨d,hd⟩ := e
    right
    rw [y_at _ _ hd]; unfold c19Weight; split <;> norm_num
  push Not at e
  left; simp [Y,N,X,e]

theorem yb (i) : 0 ≤ Y i ∧ Y i ≤ 4/361 := by rcases y_cases i with p|p <;> constructor <;> linarith
theorem zb (i) : 0 ≤ Z i ∧ Z i ≤ 4/361 := by
  have b := Nbounds (i := i) (f := Y) fun d => yb (nb i d)
  unfold Z T a; constructor <;> linarith [yb i]
theorem zo : 0 < Z O ∧ Z O < 1/600 := by
  have b := Nbounds (i := O) (f := Y) fun d => yb (nb O d)
  have e := Nmass Y O 0 fun j => (yb j).1
  rw [y_near,show c19Weight 0 = 2 by norm_num [c19Weight]] at e
  rw [Z,T,y_origin]; constructor <;> linarith
theorem eb (i) : 0 ≤ E i ∧ E i ≤ 4/361 := by
  have b := Nbounds (i := i) (f := Z) fun d => zb (nb i d)
  unfold E T a; constructor <;> linarith [zb i]
theorem eo : 0 ≤ E O ∧ E O < 1/300 := by
  have b := Nbounds (i := O) (f := Z) fun d => zb (nb O d)
  unfold E T a; constructor <;> linarith [zo]

end Dent.Point
