/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.PointResult

noncomputable section
namespace Dent.Point
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

/-- Rational numbers with odd denominator, viewed in the reals.
Only used to rule out exact cancellation of a leading coefficient. -/
def oddDen : Subring ℝ where
  carrier := {r | ∃ x y : ℤ, Odd y ∧ r * (y:ℝ) = x}
  zero_mem' := ⟨0,1,by norm_num,by norm_num⟩
  one_mem' := ⟨1,1,by norm_num,by norm_num⟩
  add_mem' := by
    rintro p q ⟨x,y,h,e⟩ ⟨u,v,k,f⟩
    refine ⟨x*v+u*y,y*v,h.mul k,?_⟩
    push_cast
    linear_combination (v:ℝ)*e + (y:ℝ)*f
  neg_mem' := by
    rintro p ⟨x,y,h,e⟩
    refine ⟨-x,y,h,?_⟩
    push_cast
    rw [neg_mul,e]
  mul_mem' := by
    rintro p q ⟨x,y,h,e⟩ ⟨u,v,k,f⟩
    refine ⟨x*u,y*v,h.mul k,?_⟩
    push_cast
    rw [← e,← f]; ring

theorem parity_nonzero {z : ℝ} (hz : z ∈ oddDen) : 1 + 2*z ≠ 0 := by
  obtain ⟨x,y,⟨m,e⟩,h⟩ := hz
  intro bad
  have b : (y:ℝ)+2*x = 0 := by linear_combination (y:ℝ)*bad - 2*h
  have k : y+2*x = 0 := by exact_mod_cast b
  omega

theorem aa : a ∈ oddDen := by
  exact ⟨313,361,by norm_num,by norm_num [a]⟩

def tailSum (f : RField) (i : Site) := (1/361:ℝ) * ∑ d, c19Weight d*f (nb i d)

theorem sum_odd {f : RField} (b : ∀ i, f i ∈ oddDen) (i : Site) : tailSum f i ∈ oddDen := by
  apply oddDen.mul_mem
  · exact ⟨1,361,by norm_num,by norm_num⟩
  apply oddDen.sum_mem
  intro d _
  apply oddDen.mul_mem _ (b _)
  unfold c19Weight
  split <;> norm_num

theorem change_T (f : RField) (i : Site) : T f i = a*f i + 2*tailSum f i := by
  unfold T N tailSum; ring

theorem T_odd {f : RField} (b : ∀ i, f i ∈ oddDen) (i : Site) : T f i ∈ oddDen := by
  rw [change_T]
  exact oddDen.add_mem (oddDen.mul_mem aa (b _))
    (oddDen.mul_mem (by norm_num) (sum_odd b _))

attribute [local irreducible] jet u v
theorem quadratures (n : ℕ) : ∀ i, u n i ∈ oddDen ∧ v n i ∈ oddDen := by
  have x (i) : X i ∈ oddDen := by unfold X; split <;> simp
  induction n using Nat.twoStepInduction with
  | zero =>
    intro i
    rw [(initial i).1,(initial i).2.1]
    exact ⟨oddDen.mul_mem aa (x i),oddDen.neg_mem (x i)⟩
  | one =>
    intro i
    rw [(initial i).2.2.1,(initial i).2.2.2.1]
    exact ⟨x i,oddDen.zero_mem⟩
  | more n p q =>
    intro i
    rw [(uv n i).1,(uv n i).2]
    exact ⟨oddDen.sub_mem (T_odd (f := u (n+1)) (fun j => (q j).1) i) (p i).1,
      oddDen.sub_mem (T_odd (f := v (n+1)) (fun j => (q j).2) i) (p i).2⟩

theorem odd_tag (n : ℕ) : ∃ z ∈ oddDen, q0 n O = 1 + 2*z := by
  induction n with
  | zero =>
    refine ⟨0,oddDen.zero_mem,?_⟩
    rw [q0,(initial O).1,(initial O).2.1,(initial O).2.2.1,(initial O).2.2.2.1]
    simp [X]
  | succ n ih =>
    obtain ⟨z,hz,r⟩ := ih
    have b := quadratures (n+1)
    refine ⟨z+ (u (n+1) O * tailSum (v (n+1)) O - v (n+1) O * tailSum (u (n+1)) O),
      oddDen.add_mem hz (oddDen.sub_mem
        (oddDen.mul_mem (b O).1 (sum_odd (fun j => (b j).2) O))
        (oddDen.mul_mem (b O).2 (sum_odd (fun j => (b j).1) O))),?_⟩
    rw [q0,(uv n O).1,(uv n O).2,change_T,change_T]
    rw [q0] at r
    linear_combination r

theorem no_tag_node (n : ℕ) : q0 n O ≠ 0 := by
  obtain ⟨_,h,e⟩ := odd_tag n
  rw [e]; exact parity_nonzero h

end Dent.Point
