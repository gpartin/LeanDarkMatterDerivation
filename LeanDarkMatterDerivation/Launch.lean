/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Flow

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate
open Complex (I)

def h : ℝ := 1/19

/-- The two loaded sites share a quarter-cycle relative phase. -/
def wave (i : Site) : ℂ := if i = O then 1 else if i = R then -I else 0
def now : Slice := ⟨wave, fun _ => 19⟩

/-- A finite set of initial quadratures. B affects only phase-neutral sites. -/
def shell : Finset Site := Finset.univ.image (nb O)
def launch (B : ℂ) : Slice :=
  ⟨fun i => if i = O then (312 - 4*I)/361 else
    if i = R then -(312/361)*I else
    if i ∈ shell then -(2/361)*lap wave i - B else 0, fun _ => 19⟩

def released (B : ℂ) := step h (launch B) now
def after (B : ℂ) := step h now (released B)

theorem compact_launch (B : ℂ) (i : Site) (hi : i ∉ insert O shell) :
    (launch B).p i = 0 ∧ now.p i = 0 := by
  have hr : R ∈ shell := Finset.mem_image.mpr ⟨0, Finset.mem_univ _,rfl⟩
  simp only [Finset.mem_insert, not_or] at hi
  have ne : i ≠ R := fun e => hi.2 (e.symm ▸ hr)
  simp [launch, now, wave,hi.1,hi.2,ne]

@[simp] theorem wave_O : wave O = 1 := by simp [wave]
@[simp] theorem wave_R : wave R = -I := by simp [wave,R_ne]

theorem lap_O : lap wave O = 24 + 2*I := by
  rw [pair_mean wave (-I) 0 (by intro d; simp [wave,face0,faceR]),wave_O]
  ring

theorem lap_R : lap wave R = -24*I - 2 := by
  rw [reverse_mean wave 1 (by intro d; simp [wave,right_face,left_face]),wave_R]
  ring

theorem lap_area (i : Site) : lap (area now) i = 19 * lap wave i := by
  simp only [lap, scalarC19Laplacian, area, now, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem release_p (B : ℂ) (i : Site) :
    (released B).p i = (1 - (wt (wave i) : ℂ)/361)*wave i -
      (launch B).p i - (2/361)*lap wave i := by
  simp only [released,step,ap,lap_area]
  have ez : wt 19 = 361 := by norm_num [wt,Complex.normSq_apply]
  simp [now,ez,h]
  ring

/-- χ has no initial gradient. Its very first deformation is caused by Ψ. -/
theorem release_c (B : ℂ) (i : Site) :
    (released B).c i = 19 - (wt (wave i) : ℂ)/19 -
      (2/6859)*star (wave i)*lap wave i := by
  have ez : wt 19 = 361 := by norm_num [wt,Complex.normSq_apply]
  have el : lap now.c i = 0 := by simp [lap,now,scalarC19Laplacian]
  simp only [released,step,ac,el,lap_area]
  simp [now,launch,ez,h]
  ring

theorem source_empty (B : ℂ) : (released B).p O = 0 := by
  rw [release_p, wave_O, lap_O]
  norm_num [launch,wt]
  ring

theorem receiver (B : ℂ) : (released B).p R = 4/361 := by
  rw [release_p,wave_R,lap_R]
  norm_num [launch,R_ne,wt]
  ring

theorem release_other (B : ℂ) (d : C19Neighbor) (hd : d ≠ 0) :
    (released B).p (nb O d) = B ∧ (released B).c (nb O d) = 19 := by
  have mem : nb O d ∈ shell := Finset.mem_image.mpr ⟨d, Finset.mem_univ _,rfl⟩
  rw [release_p,release_c]
  simp [wave,face0,faceR,hd,launch,mem,wt]

def dent : ℂ := ⟨19 - 409/6859, -4/6859⟩
theorem dent_O (B : ℂ) : (released B).c O = dent := by
  rw [release_c,wave_O,lap_O]
  apply Complex.ext <;> norm_num [wt, dent,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem dent_R (B : ℂ) : (released B).c R = star dent := by
  rw [release_c,wave_R,lap_R]
  apply Complex.ext <;> norm_num [wt,dent,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem dent_strict : 0 < wt dent ∧ wt dent < 361 := by
  norm_num [wt,dent,Complex.normSq_apply]

end Dent
