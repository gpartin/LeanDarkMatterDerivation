/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Excess
import LeanDarkMatterDerivation.Exterior

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

open V37WeakSourceBalance

theorem control (n : ℕ) :
    history 0 n = rotatingLayers h K (fun _ => r) (fun _ => bath) n := by
  have rp : (fun i => radius 0 (c19SliceKernel i)) = fun _ => r := by
    funext i; simp [radius,r]
  have pp : (fun i => population 0 (c19SliceKernel i) (FlatClock.L c19SliceKernel i)) =
      fun _ => bath := by
    funext i; simp [population,K,radius]
  unfold history bodyHistory
  rw [rp,pp]; rfl

theorem control_energy (q : ℝ) :
    actual q 0 = nativeEnergy (history 0 1) (history 0 2) O := by
  have e := (orbit_readout (fun _ => r) (fun _ => bath) (fun _ => by unfold r; norm_num)
    (fun _ => background_interior.1.le) (fun _ => background_interior.2.2.2.le) 1 O).2
  rw [control,control,measured]
  unfold h at *
  rw [e]
  simp only [meter,shift0,pk,ck,well,J,U,V,Y,ratio,bulk,sub_self,OfNat.ofNat_ne_zero,
    ne_eq,not_false_eq_true,zero_pow,mul_zero,Finset.sum_const_zero]
  norm_num [a,b,j,f,h,V2.centeredPhaseRateSq,K,w,r]
  ring

/-- Ordinary point sources matched to the two independently read central
energy slopes have different far coefficients. No dynamic tail is assumed. -/
def factor (q : ℝ) := eRate q / (12*D/χref)
def matchedDent (q : ℝ) (i : Dent.Site) := deriv (fun s => relativeDent (s*factor q) 1 i) 0
theorem lifted (p : ℝ) (g : ℝ → ℝ) (k : ℝ) (d : HasDerivAt g k 0) :
    deriv (fun s => g (s*p)) 0 = k*p := by
  have h : HasDerivAt g k ((0:ℝ)*p) := by simpa using d
  have hh := (h.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const p)).deriv
  simp only [one_mul,Function.comp_def] at hh
  exact hh

attribute [local irreducible] factor eRate actual history relativeDent
set_option maxHeartbeats 700000 in
theorem match_source (q : ℝ) :
    deriv (fun s => nativeEnergy (history (s*factor q) 1) (history (s*factor q) 2) O) 0 =
      deriv (actual q) 0 ∧
    decode (matchedDent q) O = deriv (actual q) 0 ∧
    Tendsto (fun i => latticeRadius i*matchedDent q i) cofinite
      (𝓝 (deriv (actual q) 0 / (4*Real.pi*(12*D)))) := by
  have m := measured_point_response 1
  have g : 12*D/χref*factor q = eRate q := by
    rw [factor,mul_div_cancel₀ _ (by have := background_interior.2.1; positivity)]
  have p (i) : matchedDent q i = deriv (fun s => relativeDent s 1 i) 0 * factor q := by
    rw [matchedDent,(m.2.1 i).deriv]
    exact lifted (factor q) _ _ (m.2.1 i)
  have c := (point_calibration 1).1 O
  rw [(m.1 O).deriv,ite_eq_left (show O = 0 by rfl)] at c
  rw [(dMeter q).deriv]
  refine ⟨?_,?_,?_⟩
  · exact (lifted (factor q) _ _ (m.1 O)).trans (by rw [ite_eq_left (show O = 0 by rfl),g])
  · rw [← g,← c]
    simp only [decode,FlatClock.L,radialLaplacian,p,← sub_mul,← mul_assoc,← Finset.sum_mul]
  · have t := m.2.2.mul_const (factor q)
    simp only [p,← mul_assoc]
    rw [← g, mul_div_right_comm]
    simpa only [← mul_assoc] using t

/-- One local excess on the reference background, with the independently
energy-matched ordinary point-source estimate and its far-field limit. -/
theorem local_clock_excess_with_calibration :
    ∃ s : ℝ, 0 < s ∧ Reading s ∧
      actual 5 0 = nativeEnergy (history 0 1) (history 0 2) O ∧
      decode (matchedDent 5) O = deriv (actual 5) 0 ∧
      Tendsto (fun i => latticeRadius i*matchedDent 5 i) cofinite
        (𝓝 (deriv (actual 5) 0 / (4*Real.pi*(12*D)))) ∧
      ∀ n, Tendsto (fun i => latticeRadius i *
        (V37CycleClockLoad.clock (state (path 5 0 n)) i -
          V37CycleClockLoad.clock (state (path 5 s n)) i)) cofinite (𝓝 0) := by
  obtain ⟨s,p,m⟩ := exists_local_excess
  exact ⟨s,p,m,control_energy 5,(match_source 5).2.1,(match_source 5).2.2,zero_tail 5 s⟩

end Dent.Inference
