/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReturnCuts

noncomputable section
namespace Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open G

theorem spin_wt : wt spin.val = 1 := by
  rw [spin_val,wt,Complex.normSq_neg]; exact Ring.unitI

theorem one_wt : wt one.val = 1 := by rw [one_val]; exact unit1

theorem f_pos : 0 < f := by unfold f e d denominator; positivity

attribute [local irreducible] f e signalU signalC runRing

theorem product_ok (b : G) (hb : wt b.val = 1) (z : ℤ) :
    (product b (axis z)).val = (f:ℂ)^2 * area (probe (runRing 1 b.val 4)) (axis z) := by
  rw [product,times,c4_ok b hb z,u4_ok b hb z]
  simp only [area,probe]
  ring

theorem imag_scaled (r : ℤ) (x y : ℂ) :
    (star ((r:ℂ)^2*x)*((r:ℂ)^2*y)).im = (r:ℝ)^4 * (star x*y).im := by
  rw [star_mul,star_pow,star_intCast,
    show star x*(r:ℂ)^2*((r:ℂ)^2*y) = (((r:ℝ)^4:ℝ):ℂ)*(star x*y) by push_cast;ring]
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

theorem tally_ok (b : G) (hb : wt b.val = 1) :
    (tally b:ℝ) = (f:ℝ)^4 * (star (area (probe (runRing 1 b.val 4)) far) *
      area (probe (runRing 1 b.val 4)) near).im := by
  change (((product b far).bar.mul (product b near)).val).im = _
  rw [times,barred,near,far,product_ok b hb 1,product_ok b hb 2,imag_scaled]

theorem scaled (b : G) (hb : wt b.val = 1) :
    (factor:ℝ) * axialFlow 1 b.val 4 = -4*(tally b:ℝ) := by
  rw [axialFlow,outflux,show nb near 4 = far by funext j; fin_cases j <;> rfl,
      show c19Weight 4 = 2 from rfl,tally_ok b hb]
  unfold h factor
  push_cast
  ring

theorem clock_scaled (b : G) (hb : wt b.val = 1) :
    ((signalC b near).mag:ℝ) = (f:ℝ)^2 * (361 * (clock (runRing 1 b.val 4) near)^2) := by
  have m : ((signalC b near).mag:ℝ) = (f:ℝ)^2 * wt ((runRing 1 b.val 4).c near) := by
    apply Complex.ofReal_injective
    push_cast
    exact size_enc _ _ _ (c4_ok b hb 1)
  rw [m]
  change _ = _ * (361 * (Real.sqrt (density (cz _))/19)^2)
  rw [den_c,div_pow]
  unfold wt
  rw [Real.sq_sqrt (Complex.normSq_nonneg _)]
  ring

end Dent.Ring.Return
