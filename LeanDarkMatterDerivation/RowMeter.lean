/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowEncode

noncomputable section
namespace Dent.Rows
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (Pattern standing travel EqualAt clip tick_eq record inward bond_same)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

def sensor : Site := ![1,1,0]
theorem here : inside 1 sensor := by intro j;fin_cases j <;> norm_num [sensor]
def sample (e : Mode) (s : Bool) (n : ℕ) (x : ℤ) :=
  (track e s n).b x * (track e s n).u x

theorem illuminated (d e s n) {r i} (b : r+n ≤ d) (a : inside r i) :
    area (probe (run d e s n)) i = sample e s n (i 0)*fac 1 evenMode i := by
  obtain ⟨_,u,c⟩ := core d e old (start s) n b a
  have q : area (probe (run d e s n)) i =
      area (probe (weave e (track e s n))) i := congrArg₂ (· * ·) c u
  rw [q,(split_area e _).2]
  rfl

def meter (d e s n) := inward (run d e s n) sensor

attribute [local irreducible] sample
theorem weight :
    (∑ j : C19Neighbor, if c19Coord 0 j = 1 then c19Weight j * (fac 1 evenMode (nb sensor j)).re else 0) = 4 := by
  norm_num [Fin.sum_univ_succ,c19Coord,c19Weight,fac,mask,evenMode,nb,infiniteGeometry,sensor,standing]

theorem realfac (i : Site) : (fac 1 evenMode i).im = 0 := by
  simp [fac,evenMode,mask,standing]; split_ifs <;> simp

set_option maxHeartbeats 450000
theorem cut (d e s n) (b : 2+n ≤ d) :
    meter d e s n = 4*h^2*(2/361)* (-(star (sample e s n 2)*sample e s n 1).im) := by
  have q (j : C19Neighbor) : area (probe (run d e s n)) (nb sensor j) =
      sample e s n (nb sensor j 0)*fac 1 evenMode (nb sensor j) :=
    illuminated d e s n b (outer here j)
  let x := h^2*(2/361)*(star (sample e s n 2)*sample e s n 1).im
  have t : fac 1 evenMode sensor = 1 := by norm_num [fac,mask,standing,evenMode,sensor]
  have part (j : C19Neighbor) :
      (if c19Coord 0 j = 1 then outflux h (probe (run d e s n)) sensor j else 0) =
      (if c19Coord 0 j = 1 then c19Weight j * (fac 1 evenMode (nb sensor j)).re else 0) * x := by
    split
    · rename_i g
      have a : nb sensor j 0 = 2 := by change 1 + c19Coord 0 j = 2;omega
      rw [outflux,q j,illuminated d e s n (by omega) here,a,show sensor 0 = 1 by rfl,t,mul_one,
        star_mul,mul_assoc (star (fac 1 evenMode (nb sensor j)))]
      unfold x
      simp only [Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,realfac]
      ring
    · ring
  simp only [meter,inward,part,← Finset.sum_mul,weight]
  unfold x
  ring

theorem matched_meter (d n) (b : 2+n ≤ d) :
    meter d (twist travel) true n = meter d (twist standing) true n :=
  by unfold meter run; exact same_cut d (twist travel) (twist standing) rfl old (start true) n b here

theorem all_cuts (d n) {r i} (b : r+1+n ≤ d) (a : inside r i) :
    inward (run d (twist travel) true n) i = inward (run d (twist standing) true n) i :=
  by unfold run; exact same_cut d (twist travel) (twist standing) rfl old (start true) n b a

theorem all_totals (d : ℕ) (times : Finset ℕ) (aperture : Finset Site) (r : ℕ)
    (b : ∀ n ∈ times, r+1+n ≤ d) (a : ∀ i ∈ aperture, inside r i) :
    (∑ n ∈ times, ∑ i ∈ aperture, inward (run d (twist travel) true n) i) =
    ∑ n ∈ times, ∑ i ∈ aperture, inward (run d (twist standing) true n) i :=
  Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun i hi => all_cuts d n (b n hn) (a i hi)

end Dent.Rows
