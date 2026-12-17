/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.SheetGeometry

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


/-- A positive radial drive from the unchanged sixth-power well below 19. -/
def lift (x : ℝ) := -(3*(x^2-361)^5/19^8)

structure ProfileData where
  a : ℝ
  b : ℝ
  m : ℝ
  inside : 0 < a
  deep : a < b
  low : b < 19
  loaded : 0 < m
  gap : lift b * b = 24 * (b-a)
  held : (1+40/361)*m*a = lift a*a + 24*(b-a)
  stable : (1+40/361)*a^2+m < 4*361

def inner (b : ℝ) := b - lift b*b/24
def fill (a b : ℝ) := (lift a*a + 24*(b-a))/((1+40/361)*a)

set_option maxHeartbeats 1600000 in
def exampleData : ProfileData where
  a := inner 16
  b := 16
  m := fill (inner 16) 16
  inside := by norm_num [inner,lift]
  deep := by norm_num [inner,lift]
  low := by norm_num
  loaded := by norm_num [inner,fill,lift]
  gap := by norm_num [inner,lift]
  held := by norm_num [inner,fill,lift]
  stable := by norm_num [inner,fill,lift]

variable (d : ProfileData)
def level (x : ℤ) : ℝ := if x%2 = 0 then d.a else d.b
def load (x : ℤ) : ℝ := if x%2 = 0 then d.m else 0
def freq := (1+40/361)*d.a^2+d.m
def phase := V2.harmonicPhaseStep h (freq d)

theorem freq_pos : 0 < freq d := by
  unfold freq
  have := d.loaded
  positivity

theorem phase_laws :
    wt (phase d) = 1 ∧ phase d ^ 2 = ((2-h^2*freq d : ℝ):ℂ) * phase d - 1 := by
  apply V2.harmonic_phase_step_laws
  unfold V2.centeredPhaseRateSq
  exact mul_nonneg (freq_pos d).le (by unfold h; linarith [show freq d < 4*361 from d.stable])

def medium (n : ℕ) : Slice :=
  ⟨along (fun x => ((Real.sqrt d.m:ℂ) * phase d ^ n) * stripe x),
   flat (fun x => (level d x:ℂ))⟩

theorem power (n i) : wt ((medium d n).p i) = load d (i 0) := by
  have p := (phase_laws d).1
  unfold wt at *
  simp only [medium,along,stripe,load,map_mul,map_pow,p,one_pow,
    Complex.normSq_ofReal, ← sq,Real.sq_sqrt d.loaded.le]
  split <;> simp [Complex.normSq_eq_norm_sq]

theorem area_eq (n) : area (medium d n) = fun i => (d.a:ℂ) * (medium d n).p i := by
  funext i
  unfold area medium
  simp [flat,along,level,stripe]
  split <;> simp

theorem area_eig (n i) : lap (area (medium d n)) i = 20 * area (medium d n) i := by
  rw [area_eq]
  have e (f : Field) (x : ℂ) : lap (fun j => x*f j) i = x * lap f i := by
    simp only [mean_lap,mul_sub,Finset.mul_sum,mul_left_comm x]
  rw [e]
  unfold medium
  dsimp only
  rw [eig];ring

theorem χlap (n i) : lap (medium d n).c i =
    ((12*(level d (i 0) - level d (i 0 + 1)):ℝ):ℂ) := by
  unfold medium
  dsimp only
  rw [flat_lap,show level d (i 0 + -1) = level d (i 0 + 1) by
    unfold level; rw [show (i 0 + -1)%2 = (i 0+1)%2 by omega]]
  push_cast;ring

end Dent.Sheets
