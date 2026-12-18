/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadRead
import LeanDarkMatterDerivation.ReloadCheck

noncomputable section
namespace Dent.Reload
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (EqualAt clip tick_eq inward)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.Ring.Return G

def total (d s) := ∑ j ∈ Finset.range 4, readingAt d s j

attribute [local irreducible] readN readingAt base linear
theorem signs (d) (b : 5 ≤ d) :
    readingAt d true 0 = 0 ∧ readingAt d true 1 < 0 ∧
    0 < readingAt d true 1 + readingAt d true 2 ∧
    0 < readingAt d true 2 ∧ 0 < readingAt d true 3 ∧
    readingAt d false 0 = 0 ∧ readingAt d false 1 = 0 ∧
    readingAt d false 2 = 0 ∧ readingAt d false 3 < 0 := by
  have z (s n) (a : n ≤ 3) (r : readN s n = 0) : readingAt d s n = 0 := by
    have t := conversion d s n (by omega)
    rw [r,Int.cast_zero,mul_zero] at t
    exact (mul_eq_zero.mp t).resolve_left (Rows.pos _).ne'
  have plus (s n) (a : n ≤ 3) (r : 0 < readN s n) : 0 < readingAt d s n := by
    apply (mul_pos_iff_of_pos_left (Rows.pos (n+1))).mp
    rw [conversion d s n (by omega)]
    exact mul_pos (by norm_num) (by exact_mod_cast r)
  have neg (s n) (a : n ≤ 3) (r : readN s n < 0) : readingAt d s n < 0 := by
    apply (mul_lt_mul_iff_right₀ (Rows.pos (n+1))).mp
    rw [mul_zero]
    rw [conversion d s n (by omega)]
    exact mul_neg_of_pos_of_neg (by norm_num) (by exact_mod_cast r)
  refine ⟨z _ _ (by decide) firstPair.1,neg _ _ (by decide) earlySign,?_,
    plus _ _ (by decide) afterOne.2,plus _ _ (by decide) afterTwo.2,
    z _ _ (by decide) firstPair.2.1,z _ _ (by decide) firstPair.2.2,
    z _ _ (by decide) afterOne.1,neg _ _ (by decide) secondRef⟩
  have f : Rows.factor 3 = Rows.factor 2 * (linear (base 2):ℝ)^4 := by
    have eq : base 3 = base 2 * linear (base 2) := by
      rw [show (3:ℕ) = 2+1 by rfl,base]
      unfold denominator linear;ring
    unfold Rows.factor;rw [eq];push_cast;ring
  have a : 0 < (readN true 1:ℝ)*(linear (base 2):ℝ)^4 + readN true 2 := by exact_mod_cast netSign
  apply (mul_pos_iff_of_pos_left (Rows.pos 3)).mp
  rw [mul_add,conversion d true 2 (by omega),f,mul_right_comm,conversion d true 1 (by omega)]
  linarith only [a]

theorem net (d) (b : 5 ≤ d) :
    total d false < 0 ∧ 0 < total d true ∧
    ∀ n, 2 ≤ n → n ≤ 3 → readingAt d false n < readingAt d true n := by
  obtain ⟨e,_,g,i,j,k,l,m,p⟩ := signs d b
  simp only [total,Finset.sum_range_succ,Finset.sum_range_zero]
  refine ⟨by linarith,by linarith,?_⟩
  intro n a c
  interval_cases n <;> linarith

theorem no_positive_scale (d) (b : 5 ≤ d) (e k : ℝ) (he : 0 ≤ e) (hk : 0 ≤ k) :
    k * total d false ≠ e ∨ e = 0 := by
  by_cases z : e = 0
  · exact Or.inr z
  exact Or.inl (ne_of_lt ((mul_nonpos_of_nonneg_of_nonpos hk (net d b).1.le).trans_lt
    (lt_of_le_of_ne he (Ne.symm z))))

end Dent.Reload
