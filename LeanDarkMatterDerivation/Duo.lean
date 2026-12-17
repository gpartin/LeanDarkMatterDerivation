/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Launch

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


/-- Two components of the *same* Ψ. The substrate remains live in component 2. -/
structure Duo where
  p : Field
  u : Field
  c : Field

def xy (x y : ℂ) : C3 := ![x,y,0]
def fields (s : Duo) : State Site := ⟨fun i => xy (s.p i) (s.u i),fun i => cz (s.c i)⟩
def row (s : Duo) := Slice.mk s.p s.c
def probe (s : Duo) := Slice.mk s.u s.c
def left (s : Duo) i := ap (row s) i - (wt (s.u i):ℂ) * s.p i
def right (s : Duo) i := ap (probe s) i - (wt (s.p i):ℂ) * s.u i
def reaction (s : Duo) i :=
  ac (row s) i - (wt (s.u i):ℂ)*s.c i - 2/361 * star (s.u i)*lap (area (probe s)) i

def tick (x y : Duo) : Duo :=
  ⟨fun i => 2*y.p i-x.p i+(h:ℂ)^2*left y i,
   fun i => 2*y.u i-x.u i+(h:ℂ)^2*right y i,
   fun i => 2*y.c i-x.c i+(h:ℂ)^2*reaction y i⟩

def history (x y : Duo) : ℕ → Duo
  | 0 => x
  | 1 => y
  | n+2 => tick (history x y n) (history x y (n+1))

theorem den_xy (x y) : density (xy x y) = wt x + wt y := by
  simp [xy,density,Fin.sum_univ_succ,wt]

def yz (a b : ℂ) : C3 := ![0,-a,-b]

theorem area_two (s : Duo) (i : Site) :
    (fun l => scalarC19Laplacian infiniteGeometry
      (fun j => wedge ((fields s).chi j) ((fields s).psi j) l) i) =
      yz (lap (area (row s)) i) (lap (area (probe s)) i) := by
  funext l
  fin_cases l <;> simp [fields,xy,cz,yz,wedge,row,probe,lap,scalarC19Laplacian,
    area,mul_sub,mul_add,Finset.sum_add_distrib] <;> ring

theorem pair_two (s : Duo) (i : Site) (u v : C3) :
    c3RealPair (yz (lap (area (row s)) i) (lap (area (probe s)) i))
        (c3Add (wedge v (xy (s.p i) (s.u i))) (wedge (cz (s.c i)) u)) =
      c3RealPair (xy (star (s.c i)*lap (area (row s)) i)
        (star (s.c i)*lap (area (probe s)) i)) u +
      c3RealPair (cz (star (s.p i)*lap (area (row s)) i+
        star (s.u i)*lap (area (probe s)) i)) v := by
  simp [xy,cz,yz,c3RealPair,Fin.sum_univ_succ,c3Add,wedge,Complex.mul_re,Complex.mul_im]
  ring

theorem step_xy (x y : Duo) i (u : C3) :
    c3RealPair (fun j => xy ((tick x y).p i) ((tick x y).u i) j -
        2*xy (y.p i) (y.u i) j + xy (x.p i) (x.u i) j) u =
      h^2*c3RealPair (xy (left y i) (right y i)) u := by
  simp [xy,tick,c3RealPair,Fin.sum_univ_succ,pow_two,Complex.mul_re,Complex.mul_im]
  ring

theorem pair_ab (s : Duo) (i : Site) (u : C3) :
    c3RealPair (xy (left s i) (right s i)) u =
      -(wt (s.c i)+(wt (s.p i)+wt (s.u i)))*c3RealPair (xy (s.p i) (s.u i)) u -
      2/361*c3RealPair (xy (star (s.c i)*lap (area (row s)) i)
      (star (s.c i)*lap (area (probe s)) i)) u := by
  simp [xy,left,right,ap,row,probe,c3RealPair,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
  ring

theorem pair_react (s : Duo) (i : Site) (v : C3) :
    c3RealPair (cz (reaction s i)) v =
      -(wt (s.p i)+wt (s.u i)+3*(wt (s.c i)-361)^5/19^8)*c3RealPair (cz (s.c i)) v -
      2/361*c3RealPair (cz (star (s.p i)*lap (area (row s)) i+
        star (s.u i)*lap (area (probe s)) i)) v - 2*c3RealPair (cz (lap s.c i)) v := by
  simp only [reaction,ac,row]
  generalize 3*(wt (s.c i)-361)^5/19^8 = e
  simp [cz,c3RealPair,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
  ring

theorem coupled_step (x y : Duo) :
    EulerStepForSitePotential (Stage1.incidentPotential infiniteGeometry) 1 h
      (fields x) (fields y) (fields (tick x y)) := by
  intro i u v
  simp only [← Stage1.incident_is_native]
  have hd := v37_site_slope 19 (fields y) i u v
  dsimp only at hd
  rw [spring_empty_force_pair,area_two] at hd
  have sp : (fun l => scalarC19Laplacian infiniteGeometry
      (fun j => (fields y).chi j l) i) = cz (lap y.c i) := spring_row (row y) i
  rw [sp] at hd
  have hw := (((density_line_hasDerivAt ((fields y).chi i) v).sub_const ((19:ℝ)^2)).pow 6).div_const
    (4*(19:ℝ)^8)
  refine ⟨_,hd.fun_add hw,?_⟩
  have line : c3Line ((fields y).chi i) v 0 = (fields y).chi i := by
    funext k; simp [c3Line,c3Add,c3ScaleReal]
  rw [line]
  simp only [fields,step_xy,den_xy,den_c,pair_two,pair_ab]
  simp only [tick,pair_step_c,pair_react]
  ring

theorem coupled_free (x y : Duo) :
    Stage1.FreelyEvolves h (fun n => fields (history x y n)) := by
  intro n
  simp only [history]
  exact coupled_step _ _

def count (x y : Duo) := charge (probe x) (probe y)

theorem tracer_balance (x y : Duo) i :
    count x y i - count y (tick x y) i = ∑ j, outflux h (probe y) i j := by
  rw [← balance h (probe x) (probe y) i]
  unfold count
  simp only [charge,tick,right,step,probe]
  generalize ap (Slice.mk y.u y.c) i = a
  simp [pow_two,Complex.mul_im,Complex.mul_re]
  ring

end Dent.Sheets
