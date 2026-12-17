/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Ticks

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

abbrev Samples := ℂ × ℂ × ℂ × ℂ
def input (y : ℕ → Slice) (i : Dent.Site) : Samples :=
  ((y 0).p i, (y 1).p i, (y 2).p i, (y 3).p i)
def sampleTrace (p : Samples) := record p.1 p.2.1 p.2.2.1 p.2.2.2
def report (p : Samples) := localEstimate (sampleTrace p)

theorem report_cont (p : Samples) (b : p.2.1 ≠ 0) (c : p.2.2.1 ≠ 0)
    (live : (readPair (sampleTrace p)).1 ≠ 0) : ContinuousAt report p := by
  have old : ContinuousAt (fun x : Samples => x.1 / x.2.1) p :=
    continuousAt_fst.div continuousAt_snd.fst b
  have mid : ContinuousAt (fun x : Samples => x.2.1 / x.2.2.1) p :=
    continuousAt_snd.fst.div continuousAt_snd.snd.fst c
  have new : ContinuousAt (fun x : Samples => x.2.2.2 / x.2.2.1) p :=
    continuousAt_snd.snd.snd.div continuousAt_snd.snd.fst c
  have nz : p.2.1 / p.2.2.1 ≠ 0 := div_ne_zero b c
  have v : ContinuousAt (fun x => (readPair (sampleTrace x)).1) p := by
    simp only [readPair,sampleTrace,record,beforeSq,wt,Complex.normSq_apply]
    fun_prop
  have w : ContinuousAt (fun x => (readPair (sampleTrace x)).2) p := by
    simp only [readPair,sampleTrace,record,afterSq]
    fun_prop
  exact continuousAt_const.mul (continuousAt_const.sub (w.div v live))

theorem read_exact (q s : ℝ) (hs : 0 ≤ s) :
    report (input (path q s) O) = decode (observed q s) O := center_estimate q s hs

/-- An estimate may vary by the smaller of its two strict comparison margins. -/
theorem error_budget {f g k u v : ℝ}
    (du : |u - k| < min (k - 2*f) (g - k)) (dv : |v - k| < min (k - 2*f) (g - k)) :
    2*f < u ∧ v < g := by
  have left := (abs_lt.mp (du.trans_le (min_le_left _ _))).1
  have right := (abs_lt.mp (dv.trans_le (min_le_right _ _))).2
  constructor <;> linarith only [left,right]

theorem second_live (q s : ℝ) (i : Dent.Site) : (path q s 2).p i ≠ 0 := by
  intro e
  have u := second_population q s i
  rw [e] at u
  exact background_interior.1.ne (by simpa [wt] using u)

/-- A noise radius in the four complex samples. It can shrink with the signal.
No uniform precision or sample timing accuracy is assumed. -/
theorem reliable (q s : ℝ) (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Samples, dist x (input (path q s) O) < δ →
      |report x - decode (observed q s) O| < ε := by
  have r : (readPair (sensor (path q s) 0 O)).1 ≠ 0 := by
    rw [sensor_pair q s hs,baseline]; norm_num
  have a := report_cont (input (path q s) O) (material q s hs O) (second_live q s O) r
  obtain ⟨δ,d,hδ⟩ := Metric.continuousAt_iff.mp a ε hε
  refine ⟨δ,d,fun x hx => ?_⟩
  have t := hδ hx
  rwa [Real.dist_eq,read_exact q s hs] at t

end Dent.Inference
