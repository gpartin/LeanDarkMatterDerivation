/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.PatchMeter

noncomputable section
namespace Dent.Inference.Region
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter V37WeakSourceBalance
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology


def tRate (m : ℝ) := (v₀-2*m*h^2)*dx
def kRate (m : ℝ) := r^2*(2*v₀*dv-2*(dv+v₀*tRate m)*b+2*tRate m)
def rate (m q : ℝ) := (pRate q+kRate m)/(2*h^2) +
  (6*(r^2-361)^5*dy/(4*19^8)+dy*bath/2)
def netRate (q : ℝ) := rate 0 q + 6*rate 10 q + 12*rate 15 q

theorem dT (m q) : HasDerivAt (fun s => T m (shift q s)) (tRate m) 0 := by
  convert (((dV q).sub_const (2*m*h^2)).mul (dShift q)).const_add 1 using 1
  · rfl
  rw [vZero,shift0,tRate]; ring

theorem dKinetic (m q) : HasDerivAt (fun s => kinetic m (shift q s)) (kRate m) 0 := by
  have e := dV q
  have g := dT m q
  have t : T m (shift q 0) = 1 := by rw [T,shift0];ring
  convert (((e.pow 2).sub (((e.const_mul 2).mul g).mul_const b)).add (g.pow 2)).const_mul (r^2) using 1
  · rfl
  simp only [vZero,t,kRate];ring

theorem dCost (m q) : HasDerivAt (cost m q) (rate m q) 0 := by
  have k := ((dPK q).add (dKinetic m q)).div_const (2*h^2)
  have z := dY q
  have pot := ((((z.sub_const 361).pow 6).div_const (4*19^8)).add
    ((z.mul_const bath).div_const 2)).add_const (bath^2/4)
  have spr := ((dShift q).pow 2).const_mul (m/2*r^2)
  convert (k.add pot).add spr using 1
  · rfl
  rw [yZero,shift0]; unfold rate; ring

theorem dTotal (q) : HasDerivAt (grand q) (netRate q) 0 := by
  rw [show grand q = _ from funext (tally q)]
  exact ((dCost 0 q).add ((dCost 10 q).const_mul 6)).add ((dCost 15 q).const_mul 12)

set_option maxHeartbeats 6000000 in
theorem margins :
    (49560 < 10*inferredRate ∧ 10*inferredRate < 49561) ∧
    (45302 < netRate 5 ∧ netRate 5 < 45303) ∧
    (577732 < netRate (-5) ∧ netRate (-5) < 577733) := by
  norm_num [netRate,inferredRate,rate,pRate,kRate,tRate,dv,du,dy,dx,u₀,v₀,a,b,j,
    V2.centeredPhaseRateSq,f,h,D,K,bath,Stage2.slope,w,r]


end Dent.Inference.Region
