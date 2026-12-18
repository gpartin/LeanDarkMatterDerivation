/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadOutside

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

open Dent.WakeTest.Scale (loading)
def into (v : Duo) := -∑ j, outflux h (row v) O j
def atOrigin (v : Bands) := v.a * v.p

theorem flux (v : Duo) :
    into v = -(h^2*(2/361))*(star (area (row v) O)*lap (area (row v)) O).im := by
  have id (f : Field) :
      (star (f O) * lap f O).im =
        ∑ j : C19Neighbor, c19Weight j * (star (f (nb O j))*f O).im := by
    unfold lap scalarC19Laplacian nb
    rw [Finset.mul_sum,Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [into,id,neg_mul,Finset.mul_sum]
  simp only [outflux,mul_assoc]

theorem actual {t : Duo} {v : Bands} (a : EqualAt t (weave moving v) O)
    (b : ∀ j, EqualAt t (weave moving v) (nb O j)) :
    let f := atOrigin v
    into t = -(h^2*(2/361))*(star (f 0)*line 0 f 0).im ∧
    loading t O = wt (f 0)+2/361*(star (f 0)*line 0 f 0).re := by
  have areaEq {i} (a : EqualAt t (weave moving v) i) :
      area (row t) i = waveRow 0 moving (atOrigin v) i := by
    rw [← (show area (row (weave moving v)) = waveRow 0 moving (atOrigin v) from
      (split_area moving v).1)]
    exact congrArg₂ (· * ·) a.2.2 a.1
  have l := Compact.lap_eq (areaEq a) (fun j => areaEq (b j))
  rw [lap_wave] at l
  have f : fac 0 moving O = 1 := by simp [fac,mask,moving,twist,Compact.standing,Compact.travel,O]
  have o : O 0 = 0 := rfl
  have e := areaEq a
  rw [waveRow,o,f,mul_one] at e
  rw [o,f,mul_one,show moving.k = 0 from rfl] at l
  have u : t.u O = 0 := by
    rw [a.2.1];simp [weave,waveRow,fac,mask,O]
  have r : area (probe t) O = 0 := by simp [area,probe,u]
  have k : wt (t.c O)*wt (t.p O) = wt (atOrigin v 0) := by
    rw [← e,area];unfold wt;rw [map_mul];rfl
  dsimp only
  rw [flux,loading,l,e,r,u,show wt 0 = 0 by simp [wt],add_zero,k]
  simp

theorem fromLeft {v : Bands} (a : v.p 1 = 0)
    (b : (star (atOrigin v (-1))*atOrigin v 0).im < 0) :
    0 < -(h^2*(2/361))*(star (atOrigin v 0)*line 0 (atOrigin v) 0).im := by
  have z : atOrigin v 1 = 0 := by simp [atOrigin,a]
  have t : (star (atOrigin v 0)*line 0 (atOrigin v) 0).im =
      2*(star (atOrigin v (-1))*atOrigin v 0).im := by
    norm_num [line,sides,z,Complex.mul_im,Complex.mul_re];ring
  rw [t]
  exact mul_pos_of_neg_of_neg (by norm_num [h]) (by linarith)

attribute [local irreducible] point base lineAt
theorem carried (x) :
    (areaN x).val = (base 2:ℂ)^2 * atOrigin (lineAt true 1) x := by
  have z := point_ok true 1
  rw [areaN,times,z.a x,z.p x,atOrigin,Pi.mul_apply];ring

theorem repeat_load :
    let f := atOrigin (lineAt true 1)
    (star (f (-1))*f 0).im < 0 ∧ 0 < wt (f 0)+2/361*(star (f 0)*line 0 f 0).re := by
  let f := atOrigin (lineAt true 1)
  have z : 0 < (base 2:ℝ)^4 := by have := positive 2;positivity
  have t : ((areaN (-1)).bar.mul (areaN 0)).val.im < 0 := by
    change (↑(((areaN (-1)).bar.mul (areaN 0)).y) : ℝ) < 0
    exact_mod_cast flows
  rw [times,barred,carried,carried,imag_scaled] at t
  refine ⟨by apply (mul_lt_mul_iff_right₀ z).mp;rw [mul_zero];exact t,?_⟩
  have v := point_ok true 1
  have y := axial_ok v.a v.p 0 0
  rw [Int.cast_zero] at y
  have r : 0 < (loadN 0:ℝ) := by exact_mod_cast pressed.1
  unfold loadN at r
  push_cast at r
  have k := WakeTest.Scale.dot (base 2) _ _ _ _ (carried 0) y
  have m : ((areaN 0).mag:ℝ) = (base 2:ℝ)^4 * wt (f 0) := by
    have e := WakeTest.Budget.norm_enc (m := (base 2)^2) (g := areaN 0)
      (z := f 0) (by rw [Int.cast_pow];exact carried 0)
    rw [e,Int.cast_pow,← pow_mul]
  rw [k,m] at r
  apply (mul_pos_iff_of_pos_left z).mp
  change _ < (base 2:ℝ)^4 * (wt (f 0)+2/361*(star (f 0)*line 0 f 0).re)
  change 0 < 361*((base 2:ℝ)^4*wt (f 0)) + 2*((base 2:ℝ)^4*(star (f 0)*line 0 f 0).re) at r
  linarith only [r]

attribute [local irreducible] past scene
theorem reload (d : ℕ) (hd : 7 ≤ d) :
    0 < into (past d true 1) ∧ 0 < loading (past d true 1) O ∧
    into (past d true 2) = 0 ∧ loading (past d true 2) O = 0 ∧
    0 < into (past d true 3) ∧ 0 < loading (past d true 3) O := by
  have o : inside 0 O := fun i => by simp [O]
  have g (n) (h : n ≤ 3) :
      let f := atOrigin (pre true n)
      into (past d true n) = -(Dent.h^2*(2/361))*(star (f 0)*line 0 f 0).im ∧
      loading (past d true n) O = wt (f 0)+2/361*(star (f 0)*line 0 f 0).re := by
    apply actual
    · unfold past;exact core d moving _ _ n (by omega) o
    · intro j;unfold past;exact core d moving _ _ n (by omega) (outer o j)
  have a := g 1 (by decide)
  have b := g 2 (by decide)
  have c := g 3 (by decide)
  dsimp only at a b c
  rw [a.1,a.2,b.1,b.2,c.1,c.2,show pre true 3 = lineAt true 1 from shift 1,released]
  have p : (lineAt true 1).p 1 = 0 := by
    unfold lineAt;change (back true).p 1 = 0
    rw [restored];simp [cloud]
  refine ⟨?_,?_,?_,?_,fromLeft p repeat_load.1,repeat_load.2⟩ <;>
    norm_num [pre,bands,input,Rows.start,atOrigin,cloud,line,sides,node,h,wt,
      Complex.normSq_apply,Complex.mul_im,Complex.mul_re]

end Dent.Reload
