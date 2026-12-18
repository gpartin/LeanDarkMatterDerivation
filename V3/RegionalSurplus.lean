import RegionalForward
noncomputable section
namespace DarkMatterReview
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open Dent Dent.Late Dent.Spatial
open Dent.Inference.Region (ball gather)
open DentOptics.Delay.Center Filter Topology

attribute [local irreducible] bill net normalized ledger track measuredEnergy measuredEstimate

theorem strictMargin :
    0 < ledger 37 0 ∧ 49034 * ledger 37 0 < normalized 37 0 ∧
      normalized 37 0 < 49035 * ledger 37 0 := by
  obtain ⟨a,b,c⟩ := comparisonCodes
  have l := bill_eq
  have n := evaluated (certifiedHistory 37 (by decide)) (by decide)
  have pos : (0:ℝ) < 722 * 361^37 := by positivity
  have ee : (722 * 361^37:ℝ) * ledger 37 0 = 361^37 * (bill (dataAt 37):ℝ) := by
    rw [← l]; ring
  have en : (722 * 361^37:ℝ) * normalized 37 0 = 722 * (net (dataAt 37):ℝ) := by
    rw [mul_assoc,n]
  refine ⟨?_,?_,?_⟩
  · apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 722)
    rw [l]; exact_mod_cast a
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [en,mul_left_comm,ee,← mul_assoc]
    exact_mod_cast b
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [en,mul_left_comm,ee,← mul_assoc]
    exact_mod_cast c

/-- Exact nonzero-amplitude bounds for the same two reconstructed readings. -/
theorem ratioBand : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
    0 < measuredEnergy t 37 ∧
    49034 * measuredEnergy t 37 < measuredEstimate t 37 ∧
    measuredEstimate t 37 < 49035 * measuredEnergy t 37 := by
  obtain ⟨a,b,c⟩ := strictMargin
  filter_upwards [opens (ledger_cont 37) a,
    rising ((ledger_cont 37).const_mul 49034) (regular 37) b,
    rising (regular 37) ((ledger_cont 37).const_mul 49035) c] with t u v w ht
  rw [ledger_eq,(observer t 37).1,factor,mul_left_comm 49034,mul_left_comm 49035]
  have z := sq_pos_of_pos ht
  exact ⟨mul_pos z u,mul_lt_mul_of_pos_left v z,mul_lt_mul_of_pos_left w z⟩

theorem regionalSurplus : ∀ᶠ t in 𝓝[>] (0:ℝ),
    measuredEnergy t 37 < measuredEstimate t 37 := by
  have p : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [p,ratioBand.filter_mono nhdsWithin_le_nhds] with t ht h
  obtain ⟨a,b,_⟩ := h ht
  linarith only [a,b]

open DentOptics (sampleProbe backAmp examples)

/-- Intersect the neighbourhoods before selecting one common launch. -/
theorem combinedSurplus (M : ℝ) (hM : 0 < M) :
    ∃ t : ℝ, 0 < t ∧ t < 1/M ∧ region (track t) M ∧
      Stage1.FreelyEvolves Wave.tick (DentOptics.Delay.base (track t)) ∧
      (∀ i, (track t 0).c i = 19 ∧ (track t 1).c i = 19) ∧
      (∀ i, i ∉ newsupportBox → (track t 0).p i = 0 ∧ (track t 1).p i = 0) ∧
      0 < measuredEnergy t 37 ∧ measuredEnergy t 37 < measuredEstimate t 37 ∧
      49034 * measuredEnergy t 37 < measuredEstimate t 37 ∧
      measuredEstimate t 37 < 49035 * measuredEnergy t 37 ∧
      measuredEstimate t 35 < 0 ∧ measuredEstimate t 36 < 0 ∧ 0 < measuredEstimate t 37 ∧
      ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < (backAmp (sampleProbe e)).re ∧
        Detection (track t) M e 34 ∧ Detection (track t) M e 35 ∧ Detection (track t) M e 36 := by
  have h := ((windowSigns.and ((neighbourhood M).and (readings.and control))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have c : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/M :=
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/M) : ∀ᶠ t in 𝓝 (0:ℝ), t < 1/M).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,⟨sign,hw,hr,hd⟩,ht,sm,margin,excess⟩ :=
    (h.and (b.and (c.and ((ratioBand.filter_mono nhdsWithin_le_nhds).and regionalSurplus)))).exists
  obtain ⟨pos,lo,hi⟩ := margin ht
  obtain ⟨a1,a2,a3⟩ := sign ht
  rw [← (observer t 35).1] at a1
  rw [← (observer t 36).1] at a2
  rw [← (observer t 37).1] at a3
  have w := hw ht
  obtain ⟨x,y,z⟩ := hr ht
  obtain ⟨u,v,l⟩ := hd ht
  refine ⟨t,ht,sm,w,focusPathFree t,newbaseline t,fun _ hi => newoutside t hi,
    pos,excess,lo,hi,a1,a2,a3,?_⟩
  filter_upwards [examples] with e he
  exact ⟨he.2,
    detect t M e 34 (by decide) (fun i hi => (w i hi).2.1) x u,
    detect t M e 35 (by decide) (fun i hi => (w i hi).2.2.1) y v,
    detect t M e 36 (by decide) (fun i hi => (w i hi).2.2.2) z l⟩

end DarkMatterReview
