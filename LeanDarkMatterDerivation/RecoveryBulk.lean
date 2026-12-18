/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RecoveryLaw

noncomputable section
namespace Dent.Recovery
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Dent.Late (inside inc outer)

/-- No boundary influence in a spatially constant interior. -/
def bulk (d : ℝ) : ℕ → ℝ
  | 0 | 1 => d
  | n+2 => 2*bulk d (n+1) - bulk d n - push (bulk d (n+1))

theorem cone (r d n) : ∀ {a i}, a+n ≤ r+1 → a ≤ r → inside a i →
    depth r d n i = bulk d n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro a i _ hr hi
    rw [depth,bulk,initial,ite_eq_left (inc hi hr)]
  | one =>
    intro a i _ hr hi
    rw [depth,bulk,initial,ite_eq_left (inc hi hr)]
  | more n x y =>
    intro a i h hr hi
    have eq : around (depth r d (n+1)) i = 24*bulk d (n+1) := by
      simp only [around,fun j => y (by omega) (by omega) (outer hi j),← Finset.sum_mul,total_weight]
    rw [depth,advance,eq,y (by omega) hr hi,x (by omega) hr hi,bulk]
    ring

theorem center (r d n) (h : n ≤ r) : depth r d (n+1) O = bulk d (n+1) :=
  cone _ _ _ (by omega) (by omega) (origin 0)

def lower (d : ℝ) := 3*(19-d)*((d/2)*(38-d))^5/19^10
def upper (d : ℝ) := 3*19*(d*38)^5/19^10

theorem low_pos {d : ℝ} (p : 0 < d) (q : d < 19) : 0 < lower d := by
  have : 0 < 38-d := by linarith
  have : 0 < 19-d := by linarith
  unfold lower;positivity

theorem high {z d : ℝ} (a : 0 ≤ z) (b : z ≤ d) (q : d < 19) :
    0 ≤ push z ∧ push z ≤ upper d := by
  have t : 0 ≤ 19-z := by linarith
  have u : 0 ≤ 38-z := by linarith
  have g := a.trans b
  unfold push upper
  constructor
  · positivity
  · gcongr <;> linarith

theorem low {z d : ℝ} (p : 0 < d) (a : d/2 ≤ z) (b : z ≤ d) (q : d < 19) :
    lower d ≤ push z := by
  have t : 0 ≤ 19-z := by linarith
  have u : 0 ≤ 38-d := by linarith
  have w : 0 ≤ z := by linarith
  have f : 0 ≤ 38-z := by linarith
  unfold push lower
  gcongr

def tri (n : ℕ) : ℝ := (n:ℝ)*(n+1)/2
theorem add_one (n) : tri (n+1) = tri n + ((n:ℝ)+1) := by unfold tri;push_cast;ring

/-- Control of both the speed and total recovery up to and including
the first crossing, conditional only on the preceding samples. -/
theorem estimates {d : ℝ} (p : 0 < d) (q : d < 19) (n : ℕ)
    (old : ∀ j < n, d/2 < bulk d (j+1)) :
    (n:ℝ)*lower d ≤ bulk d n - bulk d (n+1) ∧
    bulk d n - bulk d (n+1) ≤ (n:ℝ)*upper d ∧
    tri n * lower d ≤ d - bulk d (n+1) ∧
    d - bulk d (n+1) ≤ tri n * upper d := by
  induction n with
  | zero => simp [bulk,tri]
  | succ n ih =>
    obtain ⟨a,b,c,e⟩ := ih fun j hj => old j (by omega)
    have top : bulk d (n+1) ≤ d := by
      have t := mul_nonneg (show 0 ≤ tri n by unfold tri;positivity) (low_pos p q).le
      linarith
    have l := old n (by omega)
    have m := low p l.le top q
    have k := (high (by linarith : 0 ≤ bulk d (n+1)) top q).2
    rw [show n.succ + 1 = n+2 from rfl,bulk,add_one,Nat.cast_succ]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

end Dent.Recovery
