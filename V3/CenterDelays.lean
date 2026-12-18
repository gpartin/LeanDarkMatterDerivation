import CenterWindow
import CenterContrast
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

namespace Center
open Dent Dent.Late Filter Topology

/-- All comparisons and both signed readings refer to the same visit. -/
structure Detection (s : Background) (M e : ℝ) (m : ℕ) : Prop where
  passage : Visit s e m
  cleared : ∀ i, inside 1 i → depth i = 0 →
    M * arrivingLoad (trial s e m) m i < deficit (s m) i
  accumulatedInward : 0 < atScreen s e m
  finalInward : 0 < added s e m
  split : added s e m = Wave.tick^2 * (attenuation m)^2 *
    (direct (s (m+1)) + axial (s (m+1)) (attenuation m))
  greater : dominant s m

attribute [local irreducible] track series atScreen added read contrast dominant
set_option maxHeartbeats 900000
theorem detect (t M e : ℝ) (m : ℕ) (hm : 0 < m)
    (w : ∀ i, inside 1 i → remnant (track t) M m i)
    (r : both (track t) m) (d : dominant (track t) m) :
    Detection (track t) M e m := by
  have v := focusVisit t e m hm
  obtain ⟨acc,inc⟩ := r e
  refine ⟨v,?_,acc,inc,?_,d⟩
  · intro i hi plane
    exact incomingCleared v (w i hi) plane
  · exact decomposed (s := track t) (focusPathFree t) m hm e

/-- One compact preparation, flat axial start, three separate optical trials.
The arrival layers are 35, 36 and 37. The offsets vary with launch distance. -/
theorem centralDelays (M : ℝ) (hM : 0 < M) :
    ∃ t : ℝ, 0 < t ∧ t < 1/M ∧
      Stage1.FreelyEvolves Wave.tick (base (track t)) ∧
      (∀ i, (track t 0).c i = 19 ∧ (track t 1).c i = 19) ∧
      (∀ i, i ∉ newsupportBox → (track t 0).p i = 0 ∧ (track t 1).p i = 0) ∧
      region (track t) M ∧
      ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < (backAmp (sampleProbe e)).re ∧
        Detection (track t) M e 34 ∧ Detection (track t) M e 35 ∧ Detection (track t) M e 36 := by
  have h := (((neighbourhood M).and (readings.and control)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have c : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/M :=
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/M) : ∀ᶠ t in 𝓝 (0:ℝ), t < 1/M).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,⟨hw,hr,hd⟩,ht,sm⟩ := (h.and (b.and c)).exists
  have w := hw ht
  obtain ⟨x,y,z⟩ := hr ht
  obtain ⟨u,v,l⟩ := hd ht
  refine ⟨t,ht,sm,focusPathFree t,newbaseline t,fun _ hi => newoutside t hi,w,?_⟩
  filter_upwards [examples] with e he
  exact ⟨he.2,
    detect t M e 34 (by decide) (fun i hi => (w i hi).2.1) x u,
    detect t M e 35 (by decide) (fun i hi => (w i hi).2.2.1) y v,
    detect t M e 36 (by decide) (fun i hi => (w i hi).2.2.2) z l⟩

end Center
end Delay
end DentOptics
