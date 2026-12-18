/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadEncode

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

def productAt (s : Bool) (n : ℕ) (x : ℤ) :=
  (lineAt s n).b x * (lineAt s n).u x

theorem lit (d s n) {r i} (b : r+n ≤ d) (a : inside r i) :
    area (probe (scene d s n)) i = productAt s n (i 0)*fac 1 evenMode i := by
  obtain ⟨_,u,c⟩ := core d moving (node s) (back s) n b a
  have q : area (probe (scene d s n)) i =
      area (probe (weave moving (lineAt s n))) i := congrArg₂ (· * ·) c u
  rw [q,(split_area moving _).2]
  rfl

def readingAt (d s n) := inward (scene d s n) sensor

set_option maxHeartbeats 450000
theorem cut (d s n) (b : 2+n ≤ d) :
    readingAt d s n = 4*h^2*(2/361)* (-(star (productAt s n 2)*productAt s n 1).im) := by
  have q (j : C19Neighbor) : area (probe (scene d s n)) (nb sensor j) =
      productAt s n (nb sensor j 0)*fac 1 evenMode (nb sensor j) :=
    lit d s n b (outer here j)
  let x := h^2*(2/361)*(star (productAt s n 2)*productAt s n 1).im
  have t : fac 1 evenMode sensor = 1 := by norm_num [fac,mask,Compact.standing,evenMode,sensor]
  have part (j : C19Neighbor) :
      (if c19Coord 0 j = 1 then outflux h (probe (scene d s n)) sensor j else 0) =
      (if c19Coord 0 j = 1 then c19Weight j * (fac 1 evenMode (nb sensor j)).re else 0) * x := by
    split
    · rename_i g
      have a : nb sensor j 0 = 2 := by change 1 + c19Coord 0 j = 2;omega
      rw [outflux,q j,lit d s n (by omega) here,a,show sensor 0 = 1 by rfl,t,mul_one,
        star_mul,mul_assoc (star (fac 1 evenMode (nb sensor j)))]
      unfold x
      simp only [Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,realfac]
      ring
    · ring
  simp only [readingAt,inward,part,← Finset.sum_mul,weight]
  unfold x
  ring


theorem beam_ok (s n x) :
    (beam s n x).val = (base (n+1):ℂ)^2 * productAt s n x := by
  have m := point_ok s n
  rw [beam,times,m.b x,m.u x,productAt];ring

attribute [local irreducible] productAt readingAt beam readN lineAt base
theorem conversion (d s n) (b : 2+n ≤ d) :
    Rows.factor (n+1) * readingAt d s n = 8*(readN s n:ℝ) := by
  have p : (readN s n:ℝ) = -((beam s n 2).bar.mul (beam s n 1)).val.im := by
    unfold readN val;simp
  rw [cut _ _ _ b,p,times,barred,beam_ok,beam_ok,imag_scaled]
  unfold Rows.factor h
  ring

theorem same_material (d i n) (lt : n ≤ 1) :
    (scene d true n).p i = (scene d false n).p i ∧
    (scene d true n).u i = (scene d false n).u i := by
  interval_cases n
  · simp only [scene,trial,history,clip,weave,waveRow,(same_pair true).1,
      (same_pair false).1,(same_pair true).2.1,and_self]
  · simp only [scene,trial,history,clip,weave,waveRow,(same_pair true).2.2.1,
      (same_pair false).2.2.1,(same_pair true).2.2.2,and_self]

end Dent.Reload
