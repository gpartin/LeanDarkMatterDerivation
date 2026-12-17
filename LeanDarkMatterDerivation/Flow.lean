/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Base
import C19Core.Geometry

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate

/-- Oriented two-layer phase charge. The usual factor 1/h is absorbed in both sides. -/
def charge (x y : Slice) (i : Site) := (star (x.p i) * y.p i).im
def outflux (h : ℝ) (s : Slice) (i : Site) (d : C19Neighbor) : ℝ :=
  h^2 * (2/361) * c19Weight d * (star (area s (nb i d)) * area s i).im

theorem reverse_flux (h : ℝ) (s : Slice) (i : Site) (d : C19Neighbor) :
    outflux h s (nb i d) (c19Reverse d) = -outflux h s i d := by
  have e : c19Weight (c19Reverse d) = c19Weight d := LeanDirac.c19_reverse_weight d
  unfold outflux nb
  rw [infiniteGeometry.neighbor_reverse, e]
  simp [Complex.mul_im]
  ring

private theorem imag_lap (f : Field) (i : Site) :
    (star (f i) * lap f i).im =
      ∑ d : C19Neighbor, c19Weight d * (star (f (nb i d)) * f i).im := by
  unfold lap scalarC19Laplacian nb
  rw [Finset.mul_sum, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Local balance from the same area force, including nonuniform, evolving complex χ. -/
theorem balance (h : ℝ) (x y : Slice) (i : Site) :
    charge x y i - charge y (step h x y) i = ∑ d, outflux h y i d := by
  unfold outflux
  simp only [mul_assoc, ← Finset.mul_sum, ← imag_lap]
  unfold charge
  simp only [step, ap]
  generalize (wt (y.c i) + wt (y.p i)) = k
  generalize lap (area y) i = g
  simp [area, pow_two, Complex.mul_re, Complex.mul_im]
  ring

theorem total_weight : ∑ d : C19Neighbor, c19Weight d = 24 := by
  norm_num [Fin.sum_univ_succ, c19Weight]

theorem mean_lap (f : Field) (i : Site) :
    lap f i = 24 * f i - ∑ d, (c19Weight d : ℂ) * f (nb i d) := by
  have ew : ∑ d : C19Neighbor, (c19Weight d : ℂ) = 24 := by exact_mod_cast total_weight
  simp only [lap, scalarC19Laplacian, nb, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ew]

def O : Site := 0
def R : Site := nb O 0

theorem face0 (d : C19Neighbor) : nb O d ≠ O := by
  have ht : ∀ n : C19Neighbor, ∃ j, c19Coord j n ≠ 0 := by decide
  obtain ⟨j,hj⟩ := ht d
  intro e
  apply hj
  simpa [nb, O, infiniteGeometry] using congrFun e j

theorem faceR (d : C19Neighbor) : nb O d = R ↔ d = 0 := by
  constructor
  · intro h
    have ht : ∀ n : C19Neighbor, (∀ j, c19Coord j n = c19Coord j 0) → n = 0 := by decide
    apply ht d
    intro j
    simpa [nb, O, R, infiniteGeometry] using congrFun h j
  · rintro rfl
    rfl

theorem R_ne : R ≠ O := face0 0

theorem pair_mean (f : Field) (u v : ℂ)
    (h : ∀ d, f (nb O d) = if d = 0 then u else v) :
    lap f O = 24 * f O - (2 * u + 22 * v) := by
  rw [mean_lap]
  have hw : ∑ d : C19Neighbor, (c19Weight d : ℂ) = 24 := by exact_mod_cast total_weight
  have aux (d : C19Neighbor) : (c19Weight d : ℂ)*f (nb O d) =
      (c19Weight d : ℂ)*v + if d = 0 then 2*(u-v) else 0 := by
    rw [h]
    by_cases hd : d = 0
    · subst d; norm_num [c19Weight]; ring
    · simp [hd]
  simp only [aux, Finset.sum_add_distrib, ← Finset.sum_mul, hw, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

theorem right_face (d : C19Neighbor) : nb R d ≠ R := by
  have ht : ∀ n : C19Neighbor, ∃ j, c19Coord j n ≠ 0 := by decide
  obtain ⟨j,hj⟩ := ht d
  intro e
  apply hj
  simpa [nb, infiniteGeometry] using congrFun e j

theorem left_face (d : C19Neighbor) : nb R d = O ↔ d = 1 := by
  constructor
  · intro h
    have ht : ∀ n : C19Neighbor, (∀ j, c19Coord j 0 + c19Coord j n = 0) → n = 1 := by decide
    apply ht d
    intro j
    simpa [nb, O, R, infiniteGeometry] using congrFun h j
  · rintro rfl
    exact infiniteGeometry.neighbor_reverse O 0

theorem reverse_mean (f : Field) (u : ℂ)
    (h : ∀ d, f (nb R d) = if d = 1 then u else 0) :
    lap f R = 24 * f R - 2 * u := by
  rw [mean_lap]
  simp [h, mul_ite, c19Weight]

end Dent
