/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReturnReadout

noncomputable section
namespace Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open G

attribute [local irreducible] f e signalC tally factor runRing axialFlow clock

theorem factor_pos : 0 < (factor:ℝ) := by
  unfold factor
  have := f_pos
  positivity

theorem limits (x y k r s : ℝ) (p : 0 < k)
    (a : k*x = -4*r) (b : k*y = -4*s)
    (u : 1635*k < -4*r*10^9) (v : -4*r*10^9 < 1636*k)
    (w : 163*k < 4*(s-r)*10^23) (t : 4*(s-r)*10^23 < 164*k) :
    1635/10^9 < x ∧ x < 1636/10^9 ∧
    163/10^23 < x-y ∧ x-y < 164/10^23 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply (mul_lt_mul_iff_right₀ p).mp <;> linarith

theorem inward_bounds :
    1635/10^9 < axialFlow 1 (-I) 4 ∧ axialFlow 1 (-I) 4 < 1636/10^9 ∧
    163/10^23 < axialFlow 1 (-I) 4 - axialFlow 1 1 4 ∧
    axialFlow 1 (-I) 4 - axialFlow 1 1 4 < 164/10^23 := by
  have a := scaled spin spin_wt
  have b := scaled one one_wt
  rw [spin_val] at a
  rw [one_val] at b
  obtain ⟨u,v,w,t,_⟩ := orders
  apply limits _ _ _ _ _ factor_pos a b
  · exact_mod_cast u
  · exact_mod_cast v
  · exact_mod_cast w
  · exact_mod_cast t

theorem clock_order :
    (clock (runRing 1 1 4) near)^2 < (clock (runRing 1 (-I) 4) near)^2 := by
  have a := clock_scaled spin spin_wt
  have b := clock_scaled one one_wt
  rw [spin_val] at a
  rw [one_val] at b
  have p : ((signalC one near).mag:ℝ) < ((signalC spin near).mag:ℝ) := by
    exact_mod_cast orders.2.2.2.2
  rw [a,b] at p
  have q : 0 < (f:ℝ)^2 := by have := f_pos; positivity
  exact (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 361)).mp
    ((mul_lt_mul_iff_right₀ q).mp p)

set_option maxHeartbeats 3000000 in
theorem first_bound : -(4/10^9) < responseFlow 1 := by
  norm_num [responseFlow,reading,readC,readU,h,level,da,dc,gap,alpha,beta,dent,
    wt,Complex.normSq_apply,Complex.star_def,map_ofNat,Complex.mul_re,Complex.mul_im]

/-- The probe reads a positive differential on this bond for the first time.
The two nonzero transfers together point inward for each preparation. -/
theorem return_test :
    (∀ i, energy 1 (-I) i = energy 1 1 i) ∧
    (∀ n z, (runRing 1 (-I) n).p (axis z) = 0) ∧
    axialFlow 1 (-I) 3 = axialFlow 1 1 3 ∧ axialFlow 1 (-I) 3 < 0 ∧
    0 < axialFlow 1 1 4 ∧ axialFlow 1 1 4 < axialFlow 1 (-I) 4 ∧
    0 < axialFlow 1 1 3 + axialFlow 1 1 4 ∧
    axialFlow 1 1 3 + axialFlow 1 1 4 < axialFlow 1 (-I) 3 + axialFlow 1 (-I) 4 ∧
    (clock (runRing 1 1 4) near)^2 < (clock (runRing 1 (-I) 4) near)^2 := by
  have p := spin_wt
  rw [spin_val] at p
  obtain ⟨a,b,_,_,j,q,_⟩ := equal_response 1 (-I) unit1 p
  have w := first_bound
  rw [← universal 1 1 1 unit1 unit1] at w
  obtain ⟨u,_,v,t⟩ := inward_bounds
  refine ⟨a,b,j,q,?_,?_,?_,?_,clock_order⟩ <;> linarith only [j,w,u,v,t]

end Dent.Ring.Return
