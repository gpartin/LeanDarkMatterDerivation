/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.DynamicTest

noncomputable section
namespace Dent.Dynamic
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (EqualAt clip tick_eq inward)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.WakeTest.Scale (beat loading drive live)
open Dent.WakeTest.Budget (measure)

open Dent.Reload (lineAt scene cost point point_ok)
open Dent.Ring.Return (G)
theorem product (m : ℤ) (a b : G) (z w : ℂ)
    (x : a.val = m*z) (y : b.val = m*w) :
    ((a.bar.mul b).x : ℝ) = (m:ℝ)^2*(star z*w).re := by
  change (a.bar.mul b).val.re = _
  rw [G.times,G.barred,x,y,star_mul,star_intCast,
    show star z*(m:ℂ)*((m:ℂ)*w) = (((m:ℝ)^2:ℝ):ℂ)*(star z*w) by push_cast;ring]
  rw [Complex.re_ofReal_mul]

def rowUpper (d s x y) :=
  759*powerAt (scene d s 2) (Reload.site x y) -
    722*dot (scene d s 1) (scene d s 2) (Reload.site x y)
def miss (d s x y) := excess (scene d s) 1 (Reload.site x y)

attribute [local irreducible] scene point lineAt base
theorem two (d s) (hd : 7 ≤ d) (x : ℤ) (hx : x = 0 ∨ x = -1) :
    (base 3:ℝ)^2 * (rowUpper d s x 0 + rowUpper d s x 1) = (allowance s x:ℝ) ∧
    2*(miss d s x 0 + miss d s x 1) ≤ rowUpper d s x 0 + rowUpper d s x 1 := by
  have z (n) (hn : n ≤ 2) : EqualAt (scene d s n) (weave moving (lineAt s n)) (Reload.site x 0) ∧
      EqualAt (scene d s n) (weave moving (lineAt s n)) (Reload.site x 1) := by
    have r : inside 1 (Reload.site x 1) := by
      intro i;rcases hx with rfl|rfl <;> fin_cases i <;> norm_num [Reload.site]
    unfold scene lineAt
    exact ⟨core d moving _ _ n (by omega) (Reload.loc hx),core d moving _ _ n (by omega) r⟩
  obtain ⟨⟨p,u,c⟩,⟨q,v,f⟩⟩ := z 2 (by decide)
  obtain ⟨⟨p',u',_⟩,⟨q',v',_⟩⟩ := z 1 (by decide)
  constructor
  · have a := (Reload.table_ok s 1).1
    have b := point_ok s 2
    unfold allowance
    push_cast
    rw [WakeTest.Budget.norm_enc (b.p x),WakeTest.Budget.norm_enc (b.u x),
      product _ _ _ _ _ (b.p x) (a.p x),product _ _ _ _ _ (b.u x) (a.u x)]
    simp only [rowUpper,dot,powerAt,p,u,q,v,p',u',q',v']
    simp [weave,Reload.site,waveRow,fac,mask,
      moving,twist,Compact.standing,Compact.travel,evenMode,show wt 0 = 0 by simp [wt]]
    ring
  · have a : 324 ≤ wt ((scene d s 2).c (Reload.site x 0)) := by
      rw [c];exact height s x hx false
    have b : 324 ≤ wt ((scene d s 2).c (Reload.site x 1)) := by
      rw [f];exact height s x hx true
    rw [mul_add]
    exact add_le_add (bound _ _ _ _ a) (bound _ _ _ _ b)

def estimate (d s) :=
  let w := scene d s
  let q := observed (w 1) (w 2) (w 3)
  q (Reload.site 0 0) + q (Reload.site (-1) 0) + q (Reload.site 0 1) + q (Reload.site (-1) 1)

theorem under (d : ℕ) (hd : 7 ≤ d) (s : Bool) :
    estimate d s < cost d s 2 := by
  obtain ⟨a,b⟩ := two d s hd 0 (Or.inl rfl)
  obtain ⟨c,e⟩ := two d s hd (-1) (Or.inr rfl)
  have z : (allowance s 0:ℝ) + allowance s (-1) < 0 := by
    cases s
    · exact_mod_cast limits.2
    · exact_mod_cast limits.1
  have p : 0 < (base 3:ℝ)^2 := by have := positive 3;positivity
  have l : rowUpper d s 0 0 + rowUpper d s 0 1 +
      (rowUpper d s (-1) 0 + rowUpper d s (-1) 1) < 0 := by
    apply (mul_lt_mul_iff_right₀ p).mp
    rw [mul_zero,mul_add,a,c];exact z
  simp only [miss,excess,Nat.reduceAdd] at b e
  simp only [estimate,cost,Reload.bill,Nat.reduceAdd]
  linarith only [b,e,l]

end Dent.Dynamic
