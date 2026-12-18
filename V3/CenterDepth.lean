import CenterOptics
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

namespace Center
open Dent Dent.Late Filter Topology

/-- A strict radial comparison on the complete 3 by 3 by 3 neighbourhood. -/
def testRow (a b : Col) (x y z : K) : Prop :=
  0 < tri a.f x y z ∧ 361 * tri a.f x y z < tri b.f x y z ∧
    (0 < x.val + y.val + z.val → tri b.f x y z < tri b.f 0 0 0)

set_option maxHeartbeats 1200000 in
theorem allDepths {i : Site} (hi : inside 1 i) :
    testRow (dataAt 34) (dataAt 35) (idx i 0) (idx i 1) (idx i 2) ∧
    testRow (dataAt 35) (dataAt 36) (idx i 0) (idx i 1) (idx i 2) ∧
    testRow (dataAt 36) (dataAt 37) (idx i 0) (idx i 1) (idx i 2) := by
  have all : ∀ u v w : Fin 2,
      let x := u.castLE (by decide : 2 ≤ 5)
      let y := v.castLE (by decide : 2 ≤ 5)
      let z := w.castLE (by decide : 2 ≤ 5)
      testRow (dataAt 34) (dataAt 35) x y z ∧ testRow (dataAt 35) (dataAt 36) x y z ∧ testRow (dataAt 36) (dataAt 37) x y z := by
    unfold testRow
    decide +kernel
  exact all ⟨_,Nat.lt_succ_of_le (limit_idx hi 0)⟩ ⟨_,Nat.lt_succ_of_le (limit_idx hi 1)⟩
    ⟨_,Nat.lt_succ_of_le (limit_idx hi 2)⟩

theorem radialPositive {i : Site} (hi : inside 1 i) (hne : i ≠ Dent.O) : 0 < rank i := by
  have e := radial hi
  by_contra! h
  have z : rank i = 0 := by omega
  rw [z,Nat.cast_zero] at e
  apply hne
  funext j
  change i j = 0
  fin_cases j <;> simp <;> nlinarith [sq_nonneg (i 0),sq_nonneg (i 1),sq_nonneg (i 2)]

theorem scaledDepth {i : Site} {n r : ℕ} {a : Col}
    (w : holds (series n 0) n r a) (hi : inside r i) :
    361^n * depthCoeff n i 0 = (pairs a.f i:ℝ) := by
  have z := (w i hi).2.2
  simp only [depthCoeff,delta,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
  linarith only [z]

attribute [local irreducible] track series depthCoeff
theorem rowOrder {n r q : ℕ} {i : Site} {a b : Col}
    (hi : inside 1 i) (u : holds (series n 0) n r a) (v : holds (series (n+1) 0) (n+1) q b)
    (hr : 1 ≤ r) (hq : 1 ≤ q) (h : testRow a b (idx i 0) (idx i 1) (idx i 2)) :
    0 < depthCoeff n i 0 ∧ depthCoeff n i 0 < depthCoeff (n+1) i 0 ∧
      (i ≠ Dent.O → depthCoeff (n+1) i 0 < depthCoeff (n+1) Dent.O 0) := by
  have l := scaledDepth u (inc hi hr)
  have f := scaledDepth v (inc hi hq)
  have o := scaledDepth v (i := Dent.O) (by simp [inside,Dent.O])
  obtain ⟨p,rise,center⟩ := h
  refine ⟨?_,?_,?_⟩
  · apply pos_of_mul_pos_right _ (by positivity : (0:ℝ) ≤ 361^n)
    rw [l]
    exact_mod_cast (show 0 < pairs a.f i from p)
  · apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 361^(n+1))
    rw [f,pow_succ',mul_assoc,l]
    exact_mod_cast (show 361 * pairs a.f i < pairs b.f i from rise)
  · intro ne
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 361^(n+1))
    rw [f,o]
    exact_mod_cast (show pairs b.f i < pairs b.f Dent.O from center (radialPositive hi ne))


end Center
end Delay
end DentOptics
