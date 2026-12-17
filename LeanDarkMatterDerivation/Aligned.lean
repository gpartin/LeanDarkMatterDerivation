/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Tail
import LeanGravityDerivation.Stage2.PointSource

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

def state (s : Slice) : State Dent.Site := ⟨fun j => cz (s.p j),fun j => cz (s.c j)⟩
def advance (x y : Slice) : Slice :=
  ⟨fun i => 2*y.p i - x.p i + (h:ℂ)^2 *
      (-((wt (y.c i)+wt (y.p i) : ℝ) : ℂ) * y.p i),
   fun i => 2*y.c i - x.c i + (h:ℂ)^2 *
      (-((wt (y.p i)+w (wt (y.c i)) : ℝ) : ℂ)*y.c i - 2*lap y.c i)⟩

theorem aligned_step (x y : Slice) :
    EulerStepForSitePotential (Stage1.incidentPotential infiniteGeometry) 1 h
      (state x) (state y) (state (advance x y)) := by
  intro i u v
  simp only [← Stage1.incident_is_native]
  have hd := v37_site_slope 19 (state y) i u v
  dsimp only at hd
  have zero : (fun l => scalarC19Laplacian infiniteGeometry
      (fun j => wedge ((state y).chi j) ((state y).psi j) l) i) = c3Zero := by
    funext l; fin_cases l <;> simp [state,cz,wedge,scalarC19Laplacian,c3Zero]
  rw [spring_empty_force_pair,zero] at hd
  have hw := (((density_line_hasDerivAt ((state y).chi i) v).sub_const ((19:ℝ)^2)).pow 6).div_const
    (4*(19:ℝ)^8)
  refine ⟨_,hd.fun_add hw,?_⟩
  have line : c3Line ((state y).chi i) v 0 = (state y).chi i := by
    funext k; simp [c3Line,c3Add,c3ScaleReal]
  rw [line]
  have f (r : ℝ) (p : ℂ) (b : C3) :
      c3RealPair (cz (-(r:ℂ)*p)) b = -r*c3RealPair (cz p) b := by
    simp [cz,c3RealPair,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]; ring
  have g (r : ℝ) (p l : ℂ) (b : C3) :
      c3RealPair (cz (-(r:ℂ)*p-2*l)) b =
      -r*c3RealPair (cz p) b - 2*c3RealPair (cz l) b := by
    simp [cz,c3RealPair,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]; ring
  have zz (b : C3) : c3RealPair c3Zero b = 0 := by simp [c3RealPair,c3Zero]
  have sr := spring_row y i
  simp only [native] at sr
  simp only [state,advance,pair_step_c,den_c,zz,sr,g,f,w]
  ring

def stream (x y : Slice) : ℕ → Slice
  | 0 => x
  | 1 => y
  | n+2 => advance (stream x y n) (stream x y (n+1))

theorem free_stream (x y : Slice) :
    Stage1.FreelyEvolves h (fun n => state (stream x y n)) := by
  intro n
  have e : stream x y (n+2) = advance (stream x y n) (stream x y (n+1)) := by rw [stream]
  simp only [e]
  exact aligned_step _ _

theorem bill (x y : Slice) (i : Dent.Site) :
    nativeEnergy (state x) (state y) i =
    (wt (y.p i-x.p i)+wt (y.c i-x.c i))/(2*h^2) +
    ((wt (x.c i)-361)^6/(4*19^8) + wt (x.c i)*wt (x.p i)/2 + wt (x.p i)^2/4) +
    ∑ d, c19Weight d/2 * wt (x.c (nb i d)-x.c i) := by
  have cd (p q : ℂ) : density (difference (cz p) (cz q)) = wt (q-p) := by
    simp [density,difference,cz,Fin.sum_univ_succ,wt]
  have ar (p q : ℂ) : wedge (cz p) (cz q) = c3Zero := by
    funext l; fin_cases l <;> simp [wedge,cz,c3Zero]
  have z : density (difference c3Zero c3Zero) = 0 := by simp [density,difference]
  norm_num [nativeEnergy,state,Stage1.onsite,Stage1.bond,cd,ar,z,h,
    V37Substrate.chi0,V37Substrate.radialWell,nb]

end Dent.Inference
