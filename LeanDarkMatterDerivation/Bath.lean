/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Witness
import LeanGravityDerivation.Stage2

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

def kick (p c a : ℂ) : State Site :=
  ⟨fun j => c3Add (px (if j = O then a else 0)) (cz p), fun _ => cz c⟩

theorem kick_area (p c a : ℂ) :
    (fun l => scalarC19Laplacian infiniteGeometry
      (fun j => wedge ((kick p c a).chi j) ((kick p c a).psi j) l) O) =
      middle (-(24*c*a)) := by
  have m := area_row ⟨fun j => if j = O then a else 0,fun _ => c⟩ O
  rw [mean_lap] at m
  simp [area,face0] at m
  rw [mul_assoc]
  convert m using 1
  funext l
  congr 1
  funext j
  fin_cases l <;> simp [native,kick,px,cz,c3Add,wedge]

def z : ℂ := V2.harmonicPhaseStep h K
def beta : ℝ := 48/361

def following (p c a : ℂ) : C3 :=
  c3Add (px (((h^2*beta:ℝ):ℂ)*star p*c*a))
    (cz ((z - ((h^2*(1+beta)*wt a:ℝ):ℂ))*c))

theorem bath_pair (p c a : ℂ) (v : C3) (hp : wt p = bath) (hc : wt c = χref^2) :
    c3RealPair (fun j => following p c a j - 2*cz c j + cz (star z*c) j) v +
    h^2*((wt a + wt p + 3*(wt c-19^2)^5/19^8)*c3RealPair (cz c) v +
      2/19^2*c3RealPair (middle (-(24*c*a))) (wedge v (c3Add (px a) (cz p)))) = 0 := by
  rw [hp,hc]
  have aux : bath + 3*(χref^2 - 19^2)^5/19^8 = K := rfl
  rw [add_assoc (wt a),aux]
  simp [pow_two,following,z,V2.harmonicPhaseStep,beta,wt,Complex.normSq_apply,c3RealPair,px,cz,
    middle,wedge,c3Add,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
  ring

/-- All three complex χ directions of the incident equation on the populated reference.
The previous χ is the inverse phase step. The previous Ψ drops out of this row. -/
theorem bath_step (p c a : ℂ) (hp : wt p = bath) (hc : wt c = χref^2) (v : C3) :
    ∃ g : ℝ, HasDerivAt (fun t => Stage1.incidentPotential infiniteGeometry (kick p c a) O
      (c3Line ((kick p c a).psi O) c3Zero t) (c3Line (cz c) v t)) g 0 ∧
    c3RealPair (fun j => following p c a j - 2*cz c j + cz (star z*c) j) v + h^2*g = 0 := by
  simp only [← Stage1.incident_is_native]
  have hd := v37_site_slope 19 (kick p c a) O c3Zero v
  dsimp only at hd
  rw [kick_area,spring_empty_force_pair] at hd
  have hw := (((density_line_hasDerivAt (cz c) v).sub_const ((19:ℝ)^2)).pow 6).div_const
    (4*(19:ℝ)^8)
  refine ⟨_,hd.fun_add hw,?_⟩
  have zspring : (fun k => scalarC19Laplacian infiniteGeometry
      (fun j => (kick p c a).chi j k) O) = c3Zero := by
    funext k; simp [scalarC19Laplacian,kick,c3Zero]
  have den : density ((kick p c a).psi O) = wt a + wt p := by
    simp [kick,density,px,cz,c3Add,Fin.sum_univ_succ,wt]
  have pairzero (x : C3) : c3RealPair x c3Zero = 0 ∧ c3RealPair c3Zero x = 0 := by
    simp [c3RealPair,c3Zero]
  have line : c3Line (cz c) v 0 = cz c := by funext k; simp [c3Line,c3Add,c3ScaleReal]
  have D : c3Add (wedge v ((kick p c a).psi O)) (wedge ((kick p c a).chi O) c3Zero) =
      wedge v (c3Add (px a) (cz p)) := by
    funext k; fin_cases k <;> simp [kick,wedge,c3Zero,c3Add]
  rw [line,zspring,D,den,(pairzero _).1,(pairzero _).2, den_c]
  simp only [kick,den_c]
  convert bath_pair p c a v hp hc using 1
  ring

def margin (t : ℝ) := 2*(1+beta)*z.re - h^2*(beta^2*bath+(1+beta)^2*t)

theorem bath_change (p c a : ℂ) (hp : wt p = bath) (hc : wt c = χref^2) :
    density (following p c a) - χref^2 = -χref^2*h^2*wt a*margin (wt a) := by
  have hz : Complex.normSq z = 1 :=
    (V2.harmonic_phase_step_laws h K background_interior.2.2.1.le).1
  have sub (k : ℝ) : Complex.normSq (z - (k:ℂ)) = 1 - 2*z.re*k + k^2 := by
    rw [← hz]
    simp [Complex.normSq_apply]
    ring
  unfold wt at hp hc
  have sum (u v : ℂ) : density (c3Add (px u) (cz v)) = Complex.normSq u + Complex.normSq v := by
    simp [density,c3Add,Fin.sum_univ_succ,px,cz]
  have hs : Complex.normSq (star p) = bath := by simpa using hp
  rw [following,sum]
  simp only [Complex.normSq_mul,Complex.normSq_ofReal,hs,hc,sub,margin,wt]
  ring

theorem margin_gt (t : ℝ) (ht : t ≤ 1) : 2 < margin t := by
  have hk : K < 56 := by norm_num [K,bath,Stage2.slope,w]
  have hb : bath < 63 := by norm_num [bath,Stage2.slope,w]
  unfold margin z V2.harmonicPhaseStep beta h
  dsimp only
  linarith

theorem bath_dent (p c a : ℂ) (hp : wt p = bath) (hc : wt c = χref^2)
    (ha : 0 < wt a) (hu : wt a ≤ 1) : density (following p c a) < χref^2 := by
  have he := bath_change p c a hp hc
  have hm := margin_gt _ hu
  have pos : 0 < χref^2*h^2*wt a*margin (wt a) := by unfold h; positivity
  linarith

end Dent
