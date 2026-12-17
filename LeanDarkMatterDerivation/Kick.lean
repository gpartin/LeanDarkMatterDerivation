/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Aligned

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

def r : ℝ := χref
def P := Real.sqrt bath
def f := r^2+bath
def wave := V2.harmonicPhaseStep h f
def a := 1-h^2*f/2
def b := 1-h^2*K/2
def j := h^2 * V2.centeredPhaseRateSq h f
theorem p2 : P^2 = bath := Real.sq_sqrt background_interior.1.le
theorem wz : wt z = 1 := (V2.harmonic_phase_step_laws h K background_interior.2.2.1.le).1
theorem wp : wt wave = 1 := (V2.harmonic_phase_step_laws h f background_interior.2.2.2.le).1
theorem im2 : wave.im^2 = j := by
  unfold wave V2.harmonicPhaseStep j
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ V2.centeredPhaseRateSq h f from background_interior.2.2.2.le)]

def mark (i : Dent.Site) (s : ℝ) := if i = O then s else 0
def boost (q s : ℝ) : ℂ := ⟨1+s,wave.im*q*s⟩
def shift (q s : ℝ) := h^2*bath*((1+s)^2+j*q^2*s^2-1)
def prevP (q s : ℝ) : ℂ :=
  ((2-h^2*(r^2+wt (P*boost q s)):ℝ):ℂ)*(P*boost q s)-P*wave
def pre (q s : ℝ) : Slice := ⟨fun i => prevP q (mark i s),fun _ => r*star z⟩
def hit (q s : ℝ) : Slice := ⟨fun i => P*boost q (mark i s),fun _ => r⟩
def after (q s : ℝ) : Slice :=
  ⟨fun _ => P*wave,fun i => r*(z-(shift q (mark i s):ℂ))⟩
def path (q s : ℝ) := stream (pre q s) (hit q s)

theorem boost_norm (q s) : wt (P*boost q s) = bath*((1+s)^2+j*q^2*s^2) := by
  rw [← p2,← im2]
  rw [wt,Complex.normSq_mul,Complex.normSq_ofReal]
  simp only [boost,Complex.normSq_apply]
  ring

theorem phase : z + star z = ((2-h^2*K : ℝ):ℂ) := by
  apply Complex.ext <;> simp only [z,V2.harmonicPhaseStep,Complex.add_re,Complex.add_im,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring

theorem release (q s) : path q s 2 = after q s := by
  change advance (pre q s) (hit q s) = _
  have eq (i) : lap (fun _ => (r:ℂ)) i = 0 := by simp [lap,scalarC19Laplacian]
  have den : wt (r:ℂ) = r^2 := by simp [wt,pow_two]
  have kk : K = bath+w (r^2) := rfl
  unfold advance
  simp only [eq,hit,pre,after,den]
  apply congrArg₂ Slice.mk
  · funext i; unfold prevP; push_cast; ring
  · funext i
    rw [boost_norm,show star z = ((2-h^2*K:ℝ):ℂ) - z by rw [← phase]; ring,kk]
    unfold shift; push_cast; ring

theorem native_free (q s) :
    Stage1.FreelyEvolves h (fun n => state (path q s n)) := free_stream _ _

theorem unmarked (q s i) :
    (path q s 0).c i = (path q 0 0).c i ∧ (path q s 1).c i = (path q 0 1).c i ∧
    (path q s 2).p i = (path q 0 2).p i := by
  rw [release,release]; exact ⟨rfl,rfl,rfl⟩

theorem untouched (q s i) (e : i ≠ O) :
    (path q s 0).p i = (path q 0 0).p i ∧ (path q s 1).p i = (path q 0 1).p i := by
  simp [path,stream,pre,hit,mark,e]

theorem atCenter (q s) : lap (after q s).c O = -24*(r:ℂ)*shift q s := by
  have shell (d : C19Neighbor) : (after q s).c (nb O d) = (r:ℂ)*z := by
    simp [after,mark,face0,shift]
  have weights : ∑ d : C19Neighbor, (c19Weight d : ℂ) = 24 := by exact_mod_cast total_weight
  simp only [mean_lap,shell,← Finset.sum_mul,weights]
  simp [after,mark]; ring

end Dent.Inference
