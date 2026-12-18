/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.WakeInput

noncomputable section
namespace Dent.WakeTest
open Dent.Ring.Return
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


def padN (i : Site) : ℤ := if i = O ∨ i = W then 1 else 0
def beforeN (i : Site) : G := ⟨0,-d*padN i⟩
def uN (k : Bool) (i : Site) : G := ⟨d*padN i,if k ∧ i = O then 19 else 0⟩
def baseN (i : Site) : G :=
  if i = O then ⟨19*d-409,-4⟩ else if i = R then ⟨19*d-409,4⟩ else ⟨19*d,0⟩
def cN (s l : Bool) (i : Site) :=
  (if s then baseN i else ⟨19*d,0⟩).sub (if l then ⟨405*padN i,0⟩ else zero)
def areaN (s l k : Bool) (i : Site) := (cN s l i).mul (uN k i)

def advanceU (s l k : Bool) (i : Site) :=
  probeNum d (beforeN i) zero (uN k i) (cN s l i) (diff (areaN s l k) i)
def advanceC (s l k : Bool) (i : Site) :=
  chiNum d ⟨19*d,0⟩ zero (uN k i) (cN s l i) zero (diff (areaN s l k) i) (diff (cN s l) i)
def advanced (s l k : Bool) (i : Site) := (advanceC s l k i).mul (advanceU s l k i)

theorem before_ok (s : Bool) (i : Site) : (beforeN i).val = d*(prior s).u i := by
  rw [val_eq]
  simp [beforeN,padN,prior,oldU,pad];split_ifs <;> ring

theorem u_okay (s l k : Bool) : enc d (uN k) (sample s l k).u := by
  intro i
  rw [val_eq]
  simp only [uN,sample,sense,padN,pad,d]
  split_ifs <;> push_cast <;> ring

theorem base_ok (i : Site) : (baseN i).val = d*(released 0).c i := by
  rw [profile]
  unfold baseN
  split_ifs <;> apply Complex.ext <;>
    norm_num [val,d,dent,Complex.mul_re,Complex.mul_im]

theorem c_okay (s l k : Bool) : enc d (cN s l) (sample s l k).c := by
  intro i
  rw [cN,minus]
  have a : (if s then baseN i else (⟨19*d,0⟩ : G)).val =
      d*(if s then (released 0).c i else 19) := by
    cases s
    · rw [val_eq];simp;ring
    · exact base_ok i
  have b : (if l then (⟨405*padN i,0⟩ : G) else zero).val =
      d*(if l then 405/6859*pad i else 0) := by
    rw [val_eq]; unfold padN pad
    split_ifs <;> norm_num [d,zero]
  rw [a,b,← mul_sub];rfl

theorem area_ok (s l k : Bool) :
    enc (d^2) (areaN s l k) (area (probe (sample s l k))) :=
  area_enc (c_okay s l k) (u_okay s l k)

theorem zeroP (s l k : Bool) (i : Site) (g : i 0 ≤ 0) : (sample s l k).p i = 0 := by
  cases s
  · rfl
  · exact gone i g

attribute [local irreducible] probeNum chiNum diff sample

theorem advanced_ok (s l k : Bool) (i : Site) (g : i 0 ≤ 0) :
    (advanced s l k i).val = (e:ℂ)^2 * area (probe (next s l k)) i := by
  have a : (diff (areaN s l k) i).val = (d:ℂ)^2*lap (area (probe (sample s l k))) i := by
    rw [diff_enc (area_ok s l k),Int.cast_pow]
  have b : zero.val = d * (sample s l k).p i := by rw [zeroP _ _ _ i g,mul_zero];rfl
  have c : G.val ⟨19*d,0⟩ = d * (prior s).c i := by rw [val_eq];simp [prior];ring
  have u : (advanceU s l k i).val = e*(next s l k).u i :=
    probe_ok d _ _ _ _ _ (prior s) (sample s l k) i (before_ok s i) b
      (u_okay s l k i) (c_okay s l k i) a
  have v : (advanceC s l k i).val = e*(next s l k).c i :=
    nodeC d _ _ _ _ _ (prior s) (sample s l k) i c (zeroP s l k i g)
      (u_okay s l k i) (c_okay s l k i) a (diff_enc (c_okay s l k) i)
  rw [advanced,times,v,u]
  simp only [area,probe];ring

end Dent.WakeTest
