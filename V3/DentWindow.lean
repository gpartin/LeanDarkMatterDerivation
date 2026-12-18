import DentClear
import DentDelayRead
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

open Dent.Late Filter Topology

attribute [local irreducible] path pattern record Dent.Spatial.sample twoMarks
/-- Use the provider's all-site window and the optical sign neighbourhood
together, before selecting any one weak positive matter amplitude. -/
theorem simultaneous (M : ℝ) (hp : 0 < M) :
    ∃ t : ℝ, 0 < t ∧ t < 1/M ∧ Signal (path t) M ∧ pattern t := by
  have w := finite_patch (P := fun i t => inside 1 i → 0 < t → record (path t) M i)
    (fun i _ => by
      by_cases hi : inside 1 i
      · exact (observes hi M).mono fun _ h _ => h
      exact Eventually.of_forall fun _ h => False.elim (hi h))
  have a := ((phase_window.and (w.and signBand)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have c : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/M :=
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/M) : ∀ᶠ t in 𝓝 (0:ℝ), t < 1/M).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,⟨ha,hw,hs⟩,hb,hc⟩ := (a.and (b.and c)).exists
  have points (i) (hi : inside 1 i) := hw i (inc hi (by decide)) hi hb
  exact ⟨t,hb,hc,⟨native_path t,baseline t,fun _ hi => outside t hi,ha hb,points,
    fun i hi => temporal hi (points i hi),
    fun i j hi hj hr => spatial hj hr (points i hi) (points j hj)⟩,hs⟩

def trial (s : Background) (e : ℝ) (m : ℕ) := runAt s (-(m:ℤ)) (sampleProbe e)

theorem earlier {s : Background} (law : Stage1.FreelyEvolves Wave.tick (base s))
    (e : ℝ) (m n : ℕ) (h : n ≤ m) (i : CubicSite) (hi : 0 ≤ depth i) :
    same (trial s e m n) (base s n) i :=
  (arrival law (-(m:ℤ)) (sampleProbe e) n i (by unfold leadPlane; omega)).1

theorem reached {s : Background} (law : Stage1.FreelyEvolves Wave.tick (base s))
    (e : ℝ) (m : ℕ) (i : CubicSite) (hi : depth i = 0) :
    (trial s e m (m+1)).psi i = Dent.px ((s (m+1)).p i) ∧
    (trial s e m (m+1)).chi i 2 = (s (m+1)).c i ∧
    Carrier.amp (trial s e m) (m+1) i = pair 0 (attenuation m) i := by
  have k : leadPlane (-(m:ℤ)) m ≤ depth i := by unfold leadPlane; omega
  have r := (arrival law (-(m:ℤ)) (sampleProbe e) m i k).2
  refine ⟨r.1,?_,?_⟩
  · exact congrFun r.2 2
  · simpa only [trial,neg_add_cancel,unitSize] using (crossed law (-(m:ℤ)) (sampleProbe e) m i k).1

end Delay
end DentOptics
