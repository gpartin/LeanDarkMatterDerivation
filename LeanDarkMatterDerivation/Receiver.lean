/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Match

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Three successive ratios, representing four local samples of one material wave.
The middle ratio is reversed so its magnitude measures the previous intensity. -/
structure Trace where
  prior : ℂ
  middle : ℂ
  later : ℂ

def record (a b c d : ℂ) : Trace := ⟨a/b, b/c, d/c⟩

/-- Common gain and phase, even site dependent, do not affect a local record. -/
theorem gain_cancel (a b c d g : ℂ) (hg : g ≠ 0) :
    record (g*a) (g*b) (g*c) (g*d) = record a b c d := by
  simp only [record,mul_div_mul_left _ _ hg]

def beforeSq (t : Trace) : ℝ :=
  2 - (t.prior + t.middle⁻¹).re - h^2 * bath * wt t.middle

def afterSq (t : Trace) : ℝ :=
  2 - (t.middle + t.later).re - h^2 * bath

def readPair (t : Trace) := (Real.sqrt (beforeSq t), Real.sqrt (afterSq t))
def localDrop (t : Trace) := 1 - (readPair t).2 / (readPair t).1
def localEstimate (t : Trace) := 48*D*localDrop t

/-- This uses only Psi. No direct chi access, site lookup at a distance, or
launch label enters the expression. The acquisition window is supplied. -/
def sensor (s : ℕ → Slice) (n : ℕ) (i : Dent.Site) :=
  record ((s n).p i) ((s (n+1)).p i) ((s (n+2)).p i) ((s (n+3)).p i)

theorem turn (x y : Slice) (i : Dent.Site) (p : y.p i ≠ 0) :
    ((x.p i)/(y.p i) + (advance x y).p i/(y.p i)).re =
      2 - h^2*(wt (y.c i)+wt (y.p i)) := by
  have e : x.p i + (advance x y).p i =
      ((2-h^2*(wt (y.c i)+wt (y.p i)):ℝ):ℂ)*y.p i := by
    simp only [advance]; push_cast; ring
  rw [← add_div,e,mul_div_cancel_right₀ _ p,Complex.ofReal_re]

theorem clock_sq (x : Slice) (i : Dent.Site) :
    Real.sqrt (h^2 * wt (x.c i)) = V37CycleClockLoad.clock (state x) i := by
  change _ = Real.sqrt (density (cz _))/19
  rw [den_c,Real.sqrt_mul (sq_nonneg h),Real.sqrt_sq (show 0 ≤ h by unfold h; norm_num)]
  unfold h; ring

/-- Exact readout in the aligned sector, using the known reference population
on the second central sample as the intensity standard. -/
theorem recover (x y : Slice) (i : Dent.Site) (p : y.p i ≠ 0)
    (ref : wt ((advance x y).p i) = bath) :
    let z := advance x y
    let t := record (x.p i) (y.p i) (z.p i) ((advance y z).p i)
    readPair t = (V37CycleClockLoad.clock (state y) i,
      V37CycleClockLoad.clock (state z) i) := by
  have b := background_interior.1
  have u : (advance x y).p i ≠ 0 := by
    intro e; rw [e] at ref
    exact b.ne (by simpa [wt] using ref)
  have w : bath * wt (y.p i / (advance x y).p i) = wt (y.p i) := by
    unfold wt at *
    rw [map_div₀,ref,mul_div_cancel₀ _ b.ne']
  dsimp only [readPair,beforeSq,afterSq,record]
  rw [inv_div,turn x y i p,turn y (advance x y) i u,ref,mul_assoc (h^2) bath,w,
    ← clock_sq,← clock_sq]
  congr 2 <;> ring

theorem second_population (q s i) : wt ((path q s 2).p i) = bath := by
  rw [release]; exact wpP

theorem material (q s : ℝ) (hs : 0 ≤ s) (i : Dent.Site) : (path q s 1).p i ≠ 0 := by
  change P * boost q (mark i s) ≠ 0
  have b : 0 < P := Real.sqrt_pos.2 background_interior.1
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr b.ne')
  intro e
  have k := congrArg Complex.re e
  change 1+mark i s = 0 at k
  unfold mark at k; split at k <;> linarith

theorem sensor_pair (q s : ℝ) (hs : 0 ≤ s) (i : Dent.Site) :
    readPair (sensor (path q s) 0 i) =
      (V37CycleClockLoad.clock (state (path q s 1)) i,
       V37CycleClockLoad.clock (state (path q s 2)) i) :=
  recover (pre q s) (hit q s) i (material q s hs i) (second_population q s i)

theorem baseline (q s : ℝ) (i : Dent.Site) :
    V37CycleClockLoad.clock (state (path q s 1)) i = χref/19 := by
  rw [← clock_sq]
  change Real.sqrt (h^2 * wt (r:ℂ)) = _
  rw [wt,Complex.normSq_ofReal,← sq,Real.sqrt_mul (sq_nonneg h),
    Real.sqrt_sq (show 0 ≤ h by unfold h; norm_num),Real.sqrt_sq (show 0 ≤ r by unfold r; norm_num)]
  unfold r h; ring

theorem local_read (q s : ℝ) (hs : 0 ≤ s) (i : Dent.Site) :
    localDrop (sensor (path q s) 0 i) = observed q s i := by
  rw [localDrop,sensor_pair q s hs,baseline]; rfl

/-- For this one-site preparation every neighboring clock equals the pre-event
local reference. This shortcut is not asserted for a general spatial profile. -/
theorem center_estimate (q s : ℝ) (hs : 0 ≤ s) :
    localEstimate (sensor (path q s) 0 O) = decode (observed q s) O := by
  rw [localEstimate,local_read q s hs,central,read,show mark O s = s by simp [mark]]

end Dent.Inference
