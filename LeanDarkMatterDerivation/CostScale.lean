/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CostData
import LeanDarkMatterDerivation.TransverseEnergy

noncomputable section
namespace Dent.WakeTest.Budget
open Dent.Dynamic (powerAt onsiteEnergy siteKinetic)
open Dent.Ring.Return
open Dent.Sheets hiding field
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G

open Dent.WakeTest.Memory
open Ring.Plane (share share_id)
open Inference.Region (ball enclosed gather)
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2


/-- Exact native energy in terms of the shared transverse observables. -/
theorem transverse_energy (x y : Duo) i :
    nativeEnergy (fields x) (fields y) i =
      siteKinetic x y i + onsiteEnergy (wt (x.c i)) (powerAt x i) +
      ∑ j, c19Weight j * ((wt (area (row x) i - area (row x) (nb i j)) +
        wt (area (probe x) i - area (probe x) (nb i j)))/722 +
        wt (x.c (nb i j)-x.c i)/2) := by
  have pd (p u q v : ℂ) : density (difference (xy p u) (xy q v)) = wt (q-p)+wt (v-u) := by
    simp [density,difference,xy,wt,Fin.sum_univ_succ]
  have cd (a b : ℂ) : density (difference (cz a) (cz b)) = wt (b-a) := by
    simp [density,difference,cz,wt,Fin.sum_univ_succ]
  have wd (p u a q v b : ℂ) :
      density (difference (wedge (cz a) (xy p u)) (wedge (cz b) (xy q v))) =
        wt (a*p-b*q)+wt (a*u-b*v) := by
    simp [density,difference,cz,xy,wedge,wt,Fin.sum_univ_succ,sub_eq_add_neg,add_comm]
  simp only [nativeEnergy,fields,pd,cd,Stage1.onsite,den_c,den_xy,
    V37Substrate.radialWell,Stage1.bond,wd,V37Substrate.chi0,area,row,probe,nb,
    siteKinetic,onsiteEnergy,powerAt,h]
  congr 1
  · ring
  · apply Finset.sum_congr rfl;intro j _;ring

/-- Expanded form for the integer certificate and the earlier comparison proofs. -/
theorem transverse (x y : Duo) i :
    nativeEnergy (fields x) (fields y) i =
      (wt (y.p i-x.p i) + wt (y.u i-x.u i) + wt (y.c i-x.c i))/(2*(1/19:ℝ)^2) +
      ((wt (x.c i)-361)^6/(4*19^8) + wt (x.c i)*(wt (x.p i)+wt (x.u i))/2 +
        (wt (x.p i)+wt (x.u i))^2/4) +
      ∑ j, c19Weight j * ((wt (area (row x) i - area (row x) (nb i j)) +
        wt (area (probe x) i - area (probe x) (nb i j)))/722 +
        wt (x.c (nb i j)-x.c i)/2) := by
  exact transverse_energy x y i

theorem norm_enc {m : ℤ} {g : G} {z : ℂ} (a : g.val = m*z) :
    (g.mag:ℝ) = (m:ℝ)^2*wt z := by
  apply Complex.ofReal_injective;push_cast;exact size_enc m g z a

theorem norm_sub {m : ℤ} {g k : G} {z w : ℂ} (a : g.val = m*z) (b : k.val = m*w) :
    ((g.sub k).mag:ℝ) = (m:ℝ)^2*wt (z-w) :=
  norm_enc (by rw [minus,a,b,mul_sub])

theorem vel_eq {m : ℤ} {g k : G} {z w : ℂ}
    (a : g.val = m*z) (b : k.val = denominator m*w) :
    (velocity m g k:ℝ) = (denominator m:ℝ)^2*wt (w-z) :=
  norm_sub b (rescale a)

variable {m : ℤ} {x y : Frame} {v w : Duo}
theorem pot_eq (a : Represents m x v) (i) :
    (potential m (x.p i) (x.u i) (x.c i):ℝ) = (normalizer m:ℝ) *
      ((wt (v.c i)-361)^6/(4*19^8) + wt (v.c i)*(wt (v.p i)+wt (v.u i))/2 +
        (wt (v.p i)+wt (v.u i))^2/4) := by
  simp only [potential,normalizer,denominator]
  push_cast
  rw [norm_enc (a.c i),norm_enc (a.p i),norm_enc (a.u i)]
  ring

theorem link_eq (a : Represents m x v) (i k) :
    (linkN m x i k:ℝ) = (normalizer m:ℝ) *
      ((wt (area (row v) i - area (row v) k) + wt (area (probe v) i - area (probe v) k))/722 +
        wt (v.c k - v.c i)/2) := by
  have b (l) : (mixedP x l).val = ((m^2:ℤ):ℂ)*area (row v) l := by
    rw [mixedP,share_id];exact area_enc a.c a.p l
  have c (l) : (mixedU x l).val = ((m^2:ℤ):ℂ)*area (probe v) l := by
    rw [mixedU,share_id];exact area_enc a.c a.u l
  simp only [linkN,normalizer,linear,denominator]
  push_cast
  rw [norm_sub (b i) (b k),norm_sub (c i) (c k),norm_sub (a.c k) (a.c i)]
  push_cast;ring

end Dent.WakeTest.Budget
