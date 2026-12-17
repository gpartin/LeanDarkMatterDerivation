/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import C19Core.Extensions.Incident
import Mathlib.Tactic.Ring

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate

abbrev Site := CubicSite
abbrev Field := Site → ℂ

/-- A transverse subspace. Prove stationarity against all three complex coordinates below. -/
structure Slice where
  p : Field
  c : Field

def px (z : ℂ) : C3 := fun j => if j = 0 then z else 0
def cz (z : ℂ) : C3 := fun j => if j = 2 then z else 0

def native (s : Slice) : State Site := ⟨fun i => px (s.p i), fun i => cz (s.c i)⟩
abbrev nb := infiniteGeometry.neighbor
def lap (f : Field) (i : Site) : ℂ := scalarC19Laplacian infiniteGeometry f i
def area (s : Slice) (i : Site) := s.c i * s.p i
def wt (z : ℂ) := Complex.normSq z

def ap (s : Slice) (i : Site) : ℂ :=
  -((wt (s.c i) + wt (s.p i) : ℝ) : ℂ) * s.p i -
    (2/361) * star (s.c i) * lap (area s) i

def ac (s : Slice) (i : Site) : ℂ :=
  -((wt (s.p i) + 3 * (wt (s.c i) - 361)^5 / 19^8 : ℝ) : ℂ) * s.c i -
    (2/361) * star (s.p i) * lap (area s) i - 2 * lap s.c i

def step (h : ℝ) (old s : Slice) : Slice :=
  ⟨fun i => 2*s.p i - old.p i + (h:ℂ)^2 * ap s i,
   fun i => 2*s.c i - old.c i + (h:ℂ)^2 * ac s i⟩

def run (h : ℝ) (x y : Slice) : ℕ → Slice
  | 0 => x
  | 1 => y
  | n+2 => step h (run h x y n) (run h x y (n+1))

@[simp] theorem den_p (z : ℂ) : density (px z) = wt z := by
  simp [density, px, Fin.sum_univ_succ, wt]

@[simp] theorem den_c (z : ℂ) : density (cz z) = wt z := by
  simp [density, cz, Fin.sum_univ_succ, wt]

def middle (z : ℂ) : C3 := fun j => if j = 1 then z else 0

theorem area_row (s : Slice) (i : Site) :
    (fun l => scalarC19Laplacian infiniteGeometry
      (fun j => wedge ((native s).chi j) ((native s).psi j) l) i) =
      middle (-lap (area s) i) := by
  funext l
  fin_cases l <;> simp [native, px, cz, wedge, middle, lap, scalarC19Laplacian,
    area, mul_sub, mul_add, Finset.sum_add_distrib]
  ring

theorem spring_row (s : Slice) (i : Site) :
    (fun l => scalarC19Laplacian infiniteGeometry (fun j => (native s).chi j l) i) =
      cz (lap s.c i) := by
  funext l
  fin_cases l <;> simp [native, cz, lap, scalarC19Laplacian]

theorem pair_area (x y g : ℂ) (u v : C3) :
    c3RealPair (middle (-g)) (c3Add (wedge v (px x)) (wedge (cz y) u)) =
      c3RealPair (px (star y*g)) u + c3RealPair (cz (star x*g)) v := by
  simp [middle, px, cz, c3RealPair, Fin.sum_univ_succ, c3Add, wedge, Complex.mul_re,
    Complex.mul_im]
  ring

theorem pair_step (h : ℝ) (x y a : ℂ) (u : C3) :
    c3RealPair (fun j => px (2*y-x+(h:ℂ)^2*a) j - 2*px y j + px x j) u =
      h^2 * c3RealPair (px a) u := by
  simp [px, c3RealPair, Fin.sum_univ_succ, pow_two, Complex.mul_re, Complex.mul_im]
  ring

theorem pair_step_c (h : ℝ) (x y a : ℂ) (u : C3) :
    c3RealPair (fun j => cz (2*y-x+(h:ℂ)^2*a) j - 2*cz y j + cz x j) u =
      h^2 * c3RealPair (cz a) u := by
  simp [cz, c3RealPair, Fin.sum_univ_succ, pow_two, Complex.mul_re, Complex.mul_im]
  ring

theorem pair_ap (s : Slice) (i : Site) (u : C3) :
    c3RealPair (px (ap s i)) u =
      -(wt (s.c i)+wt (s.p i))*c3RealPair (px (s.p i)) u -
      2/361*c3RealPair (px (star (s.c i) * lap (area s) i)) u := by
  simp [ap, px, c3RealPair, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]
  ring

theorem pair_ac (s : Slice) (i : Site) (u : C3) :
    c3RealPair (cz (ac s i)) u =
      -(wt (s.p i)+3*(wt (s.c i)-361)^5/19^8)*c3RealPair (cz (s.c i)) u -
      2/361*c3RealPair (cz (star (s.p i) * lap (area s) i)) u -
      2*c3RealPair (cz (lap s.c i)) u := by
  unfold ac
  generalize (wt (s.p i) + 3 * (wt (s.c i) - 361)^5 / 19^8) = k
  simp [cz, c3RealPair, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]
  ring

/-- Every solution in this sector solves the original action against unrestricted variations. -/
theorem native_step (h : ℝ) (x y : Slice) :
    EulerStepForSitePotential (Stage1.incidentPotential infiniteGeometry) 1 h
      (native x) (native y) (native (step h x y)) := by
  intro i u v
  simp only [← Stage1.incident_is_native]
  have hd := v37_site_slope 19 (native y) i u v
  dsimp only at hd
  rw [spring_empty_force_pair, area_row, spring_row] at hd
  have hw := (((density_line_hasDerivAt ((native y).chi i) v).sub_const ((19:ℝ)^2)).pow 6).div_const
    (4*(19:ℝ)^8)
  refine ⟨_,hd.fun_add hw,?_⟩
  have line : c3Line ((native y).chi i) v 0 = (native y).chi i := by
    funext k; simp [c3Line,c3Add,c3ScaleReal]
  rw [line]
  simp only [native, step, pair_step, pair_step_c, den_p, den_c, pair_area, pair_ap, pair_ac]
  ring

theorem free (h : ℝ) (x y : Slice) :
    Stage1.FreelyEvolves h (fun n => native (run h x y n)) := by
  intro n
  have e : run h x y (n+2) = step h (run h x y n) (run h x y (n+1)) := by rw [run]
  simp only [e]
  exact native_step h _ _

end Dent
