/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RecoveryBulk

noncomputable section
namespace Dent.Recovery
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Dent.Late (inside inc outer)

theorem shallow {d : ℝ} (p : 0 < d) (q : d ≤ 1) :
    d^5/60000 ≤ lower d ∧ upper d ≤ d^5/1300 := by
  constructor
  · calc
      _ ≤ 3*18*((d/2)*37)^5/19^10 := by
        linarith only [show 0 < d^5 by positivity]
      _ ≤ lower d := by
        unfold lower
        have a : 0 ≤ 19-d := by linarith
        have b : 0 ≤ 38-d := by linarith
        gcongr <;> linarith
  · unfold upper;linarith only [show 0 < d^5 by positivity]

theorem weak_push {d z : ℝ} (p : 0 < d) (q : d ≤ 1) (a : 0 ≤ z) (b : z ≤ d) :
    0 ≤ push z ∧ push z ≤ d/1000 := by
  obtain ⟨x,y⟩ := high a b (by linarith)
  have l : d^5 ≤ d^1 := pow_le_pow_of_le_one p.le q (by decide)
  rw [pow_one] at l
  exact ⟨x,by linarith only [y,(shallow p q).2,l,p]⟩

theorem restart (r d n i) :
    depth r d (n+2) i =
      674/361*depth r d (n+1) i - depth r d n i +
      Point.N (depth r d (n+1)) i - push (depth r d (n+1) i) := rfl

theorem spot (d : ℝ) (i : Site) : initial 0 d i = Point.X i*d := by
  have k : inside 0 i ↔ i = O := by
    constructor
    · intro a;funext j;have := abs_le.mp (a j);change i j = 0;omega
    · rintro rfl;exact origin 0
  simp [initial,Point.X,k,ite_mul]

theorem first_step (d : ℝ) (i : Site) :
    depth 0 d 2 i = 313/361*initial 0 d i + Point.Y i*d - push (initial 0 d i) := by
  have x : Point.N (initial 0 d) i = Point.Y i*d := by
    simp only [Point.N,Point.Y,spot,← mul_assoc,← Finset.sum_mul]
  rw [restart 0 d 0,depth,depth,x];ring

theorem near_first {d : ℝ} (p : 0 < d) (q : d ≤ 1) :
    (86/100*d ≤ depth 0 d 2 O ∧ depth 0 d 2 O ≤ 87/100*d) ∧
    (∀ i, i ≠ O → 0 ≤ depth 0 d 2 i ∧ depth 0 d 2 i ≤ 12/1000*d) := by
  have t := weak_push p q p.le le_rfl
  constructor
  · rw [first_step,Point.y_origin,initial,ite_eq_left (origin 0)]
    constructor <;> linarith
  · intro i b
    rw [first_step,spot,Point.X,ite_eq_right b,zero_mul,show push 0 = 0 by norm_num [push]]
    have g := Point.yb i
    constructor <;> nlinarith only [p,g.1,g.2]

theorem near_second {d : ℝ} (p : 0 < d) (q : d ≤ 1) :
    (59/100*d ≤ depth 0 d 3 O ∧ depth 0 d 3 O ≤ 64/100*d) ∧
    (∀ i, i ≠ O → depth 0 d 3 i ≤ d/5) := by
  obtain ⟨⟨x,y⟩,b⟩ := near_first p q
  constructor
  · have k := Point.Nbounds (i := O) (f := depth 0 d 2) fun j => b _ (face0 j)
    have t := weak_push p q (show 0 ≤ depth 0 d 2 O by linarith) (by linarith)
    rw [restart 0 d 1,show depth 0 d 1 = initial 0 d from rfl,initial,ite_eq_left (origin 0)]
    constructor <;> linarith
  · intro i a
    have k := Point.Nbounds (i := i) (f := depth 0 d 2) (b := d) (by
      intro j
      by_cases g : nb i j = O
      · rw [g];constructor <;> linarith
      · obtain ⟨l,r⟩ := b _ g
        exact ⟨l,by linarith⟩)
    obtain ⟨l,r⟩ := b i a
    have t := weak_push p q l (by linarith)
    rw [restart 0 d 1,show depth 0 d 1 = initial 0 d from rfl,spot,Point.X,ite_eq_right a]
    linarith

theorem single {d : ℝ} (p : 0 < d) (q : d ≤ 1) : half 0 d 3 := by
  obtain ⟨x,y⟩ := (near_first p q).1
  obtain ⟨⟨a,b⟩,c⟩ := near_second p q
  refine ⟨crosses ?_,?_⟩
  · have k : Point.N (depth 0 d 3) O ≤ 48/361*(d/5) := by
      have v : ∑ j, c19Weight j*depth 0 d 3 (nb O j) ≤ ∑ j, c19Weight j*(d/5) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (c _ (face0 j)) (weight_pos j).le
      rw [← Finset.sum_mul,total_weight] at v
      unfold Point.N;linarith
    have t := weak_push p q (show 0 ≤ depth 0 d 3 O by linarith) (by linarith)
    rw [restart 0 d 2]
    linarith
  · intro j h
    interval_cases j
    · apply before <;> rw [show depth 0 d 1 = initial 0 d from rfl,initial,ite_eq_left (origin 0)] <;> linarith
    · apply before <;> linarith
    · apply before <;> linarith

end Dent.Recovery
