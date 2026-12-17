/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Rates

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

theorem uZero (q) : U (shift q 0) = u₀ := by rw [U,yZero]; rfl
theorem vZero (q) : V (shift q 0) = v₀ := by rw [V,yZero]; rfl
theorem jZero (q) : J (shift q 0) = 1 := by rw [J,shift0]; ring

theorem dPK (q) : HasDerivAt (fun s => pk q s (shift q s)) (pRate q) 0 := by
  have t := hasDerivAt_id' (0:ℝ)
  have l := ((((dU q).mul_const a).sub_const 1).sub t).pow 2
  have m := (((dU q).sub (t.const_mul q)).pow 2).const_mul j
  convert (l.add m).const_mul bath using 1
  · rfl
  simp only [Pi.sub_apply,uZero,pRate]; ring

theorem dCK (q) : HasDerivAt (fun s => ck (shift q s)) cRate 0 := by
  have e := dV q
  have g := dJ q
  convert (((e.pow 2).sub (((e.const_mul 2).mul g).mul_const b)).add (g.pow 2)).const_mul (r^2) using 1
  · rfl
  simp only [vZero,jZero,cRate]; ring

theorem dMeter (q) : HasDerivAt (actual q) (eRate q) 0 := by
  have k := ((dPK q).add (dCK q)).div_const (2*h^2)
  have z := (dY q)
  have pot := ((((z.sub_const 361).pow 6).div_const (4*19^8)).add
    ((z.mul_const bath).div_const 2)).add_const (bath^2/4)
  have spr := ((dShift q).pow 2).const_mul (12*r^2)
  rw [show actual q = meter q from funext (measured q)]
  convert (k.add pot).add spr using 1
  · rfl
  rw [yZero,shift0]; unfold eRate; ring

set_option maxHeartbeats 2200000 in
theorem rates : 4900 < inferredRate ∧ inferredRate < 5000 ∧
    1900 < eRate 5 ∧ eRate 5 < 2100 ∧ 29000 < eRate (-5) ∧ eRate (-5) < 31000 := by
  norm_num [inferredRate,eRate,pRate,cRate,dj,dv,du,dy,dx,u₀,v₀,a,b,j,
    V2.centeredPhaseRateSq,f,h,D,K,bath,Stage2.slope,w,r]

end Dent.Inference
