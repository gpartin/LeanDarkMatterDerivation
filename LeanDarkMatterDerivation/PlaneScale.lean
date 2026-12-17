/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.PlaneSupport
import LeanDarkMatterDerivation.PlaneFields

noncomputable section
namespace Dent.Ring.Plane
open Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


def scaleD (r : ℤ) : ℤ := 361^2*r^4
def bond (b : ℂ) (n : ℕ) (i : Site) (j : C19Neighbor) :=
  -outflux h (probe (runRing 1 b n)) i j

theorem family (b : ℂ) (n : ℕ) (x y : ℤ) :
    transfer b n x y =
    bond b n (point x y) 4 + bond b n (point x y) 11 + bond b n (point x y) 13 +
    bond b n (point x y) 15 + bond b n (point x y) 17 := by
  have eq : (Finset.univ.filter (fun j : C19Neighbor => c19Coord 2 j = 1)) =
      {4,11,13,15,17} := by ext j; simp [crossing]
  unfold transfer
  rw [← Finset.sum_filter,eq]
  norm_num [Finset.sum_insert,bond]
  ring

attribute [local irreducible] runRing

theorem pair_scaled {b : ℂ} {n : ℕ} {r : ℤ} {g : Site → G}
    (p : enc (r^2) g (area (probe (runRing 1 b n)))) (i : Site) (j : C19Neighbor) :
    (scaleD r:ℝ) * bond b n i j = c19Weight j * (pair g i j:ℝ) := by
  have e : (((g (nb i j)).bar.mul (g i)).y:ℝ) = (r:ℝ)^4 *
      (star (area (probe (runRing 1 b n)) (nb i j)) *
        area (probe (runRing 1 b n)) i).im := by
    change (((g (nb i j)).bar.mul (g i)).val).im = _
    rw [times,barred,p,p,Int.cast_pow,imag_scaled]
  unfold pair scaleD bond outflux h
  push_cast
  rw [e]
  ring

theorem column_scaled {b : ℂ} {n : ℕ} {r : ℤ} {g : Site → G}
    (p : enc (r^2) g (area (probe (runRing 1 b n)))) (x y : ℤ) :
    (scaleD r:ℝ)*transfer b n x y = (column g x y:ℝ) := by
  rw [family]
  simp only [mul_add,pair_scaled p,show c19Weight 4 = 2 from rfl,
    show c19Weight 11 = 1 from rfl,show c19Weight 13 = 1 from rfl,
    show c19Weight 15 = 1 from rfl,show c19Weight 17 = 1 from rfl,one_mul]
  unfold column point
  push_cast
  rfl

theorem seven_scaled (g : ℤ → ℤ) :
    (∑ x ∈ Finset.Icc (-3:ℤ) 3, (g x:ℝ)) = (seven g:ℝ) := by
  rw [show Finset.Icc (-3:ℤ) 3 = {-3,-2,-1,0,1,2,3} by decide]
  norm_num [Finset.sum_insert,seven]
  ring

theorem plane_scaled {b : ℂ} {n : ℕ} {r : ℤ} {g : Site → G}
    (p : enc (r^2) g (area (probe (runRing 1 b n)))) (q : n ≤ 4) :
    (scaleD r:ℝ)*plane b n = (total g:ℝ) := by
  rw [finite_plane b q,Finset.mul_sum]
  simp only [Finset.mul_sum,column_scaled p,seven_scaled]
  rfl

theorem positive {r : ℤ} (q : 0 < r) : 0 < (scaleD r:ℝ) := by
  unfold scaleD; positivity

theorem second_area (b : G) (hb : wt b.val = 1) :
    enc (d^2) B₂ (area (probe (runRing 1 b.val 2))) := by
  simp only [B₂,U₂,C₂,share_id]
  exact area_enc (c_ok b hb) (u_ok b hb)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem quiet_two : total B₂ = 0 := by decide +kernel

theorem early (b : G) (hb : wt b.val = 1) :
    plane b.val 1 = 0 ∧ plane b.val 2 = 0 := by
  constructor
  · have q (i : Site) : (sensor i).im = 0 := by
      unfold sensor atSite; split_ifs <;> simp
    have v (i : Site) : (area (probe (runRing 1 b.val 1)) i).im = 0 := by
      rw [runRing]
      change ((19:ℂ)*sensor i).im = 0
      simp [Complex.mul_im,q]
    simp [plane,transfer,outflux,Complex.mul_im,v]
  · have h := plane_scaled (second_area b hb) (by decide)
    rw [quiet_two,Int.cast_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (positive (show 0 < d by decide)).ne'

end Dent.Ring.Plane
