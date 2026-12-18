import DentSignal
import DentProbe
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

open Filter Topology

/-- A signed impulse during one crossing. Positive transverse means toward O.
The "ordinary" comparison counts every term involving Ψ at the measurement. -/
structure CrossingResult (a : Probe) (D : Patch) : Prop where
  live : Stage1.FreelyEvolves Wave.tick (actual a)
  control : Stage1.FreelyEvolves Wave.tick (comparison a)
  samePsi : ∀ n : ℕ, n ≤ 3 → (actual a n).psi = (comparison a n).psi
  sameMaterial : ∀ i, material (actual a) i = material (comparison a) i
  occupied : material (actual a) O = 361/2
  residual : (actual a 2).chi O 2 = (Dent.Dynamic.after 0).c O
  sameEntrance : ∀ A, signal D A (actual a) 1 = signal D A (comparison a) 1
  straight : signal D crossAxis (actual a) 1 = 0
  forward : 0 < signal D along (actual a) 1
  maintained : signal D along (actual a) 2 = signal D along (actual a) 1
  matchedForward : signal D along (comparison a) 2 = signal D along (actual a) 2
  neutral : signal D crossAxis (comparison a) 2 = 0
  difference : signal D crossAxis (actual a) 2 - signal D crossAxis (comparison a) 2 =
    Wave.tick^2 * gain a depthDrop * a.amp^2
  inward : signal D crossAxis (comparison a) 2 < signal D crossAxis (actual a) 2

theorem matched (a : Probe) (n : ℕ) (hn : n ≤ 3) :
    (actual a n).psi = (comparison a n).psi := by
  interval_cases n
  · rfl
  · rfl
  · rw [actual,comparison,wet,dry]; rfl
  · rw [actual,comparison,rebound _ _ _ (wet a),rebound _ _ _ (dry a)]

theorem result (a : Probe) (h : baseDrop a < depthDrop) (f : 0 < (backAmp a).re * a.amp)
    (D : Patch) (hd : wide D) : CrossingResult a D := by
  obtain ⟨s,u,t,v⟩ := components a _ _ (wet a) D hd
  obtain ⟨_,_,j,k⟩ := components a _ _ (dry a) D hd
  have zero : signal D crossAxis (comparison a) 2 = 0 := by
    rw [comparison,j]; simp [gain]
  refine ⟨freely _ _,freely _ _,matched a,?_,?_,?_,?_,s,?_,?_,?_,zero,?_,?_⟩
  · intro i
    rw [actual,comparison,ordinary _ _ _ (wet a),ordinary _ _ _ (dry a)]
  · rw [actual,ordinary _ _ _ (wet a)]
    simp
  · rw [actual,wet,v2Depth]
    simp [snapshot,layer]
  · intro A
    change projection A D (spot rear (backAmp a)) (fun i => (actual a 2).chi i 0) =
      projection A D (spot rear (backAmp a)) (fun i => (comparison a 2).chi i 0)
    rw [actual,comparison,wet,dry]; rfl
  · exact f.trans_eq u.symm
  · exact v.trans u.symm
  · exact k.trans v.symm
  · rw [zero,sub_zero]; exact t
  · rw [zero,actual,t,show Wave.tick = 1/19 by rfl]
    exact mul_pos (mul_pos (by norm_num)
      (positiveGain a _ h (by norm_num [depthDrop]))) (sq_pos_of_ne_zero a.lit)

/-- The preparation is nonempty, with a whole interval of positive wave numbers.
The sign holds for any aperture including the support and all its C19 neighbors. -/
theorem weakBand : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ D, wide D →
    CrossingResult (sampleProbe e) D := by
  filter_upwards [examples] with e h
  exact result _ h.1 (by simpa [sampleProbe, exampleLaunch] using h.2)

theorem witness : ∃ e : ℝ, 0 < e ∧ CrossingResult (sampleProbe e) (expand strip) := by
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,p,h⟩ := (pos.and weakBand).exists
  exact ⟨e,p,h _ existsWide⟩

theorem atRadius (a : Probe) : rate a.amp (baseDrop a) = 0 := by
  have r := a.radius
  rw [rate,baseDrop,sub_sub_cancel,add_comm (a.amp^2)]
  simp [r]

theorem impulseValue (e : ℝ) (D : Patch) (hd : wide D) :
    signal D crossAxis (actual (sampleProbe e)) 2 =
      3 * (361 - (1 + (19 - 409/6859)^2))^5 / 19^10 := by
  rw [actual,(components _ _ _ (wet (sampleProbe e)) D hd).2.2.1,gain,
    atRadius, show Wave.tick = 1/19 by rfl]
  norm_num [sampleProbe,exampleLaunch,depthDrop,rate]

theorem impulseBounds (e : ℝ) (D : Patch) (hd : wide D) :
    let s := signal D crossAxis (actual (sampleProbe e)) 2
    1568 / 10^15 < s ∧ s < 1569 / 10^15 := by
  rw [impulseValue e D hd]
  norm_num

/-- Combine the native Maxwell sample and the matched measurement on the same preparation. -/
theorem opticalWitness :
    ∃ e : ℝ, 0 < e ∧
      let a := sampleProbe e
      Stage1.FreelyEvolves Wave.tick (beam a.toLaunch e) ∧
      (actual a 1).chi rear = frame e ((beam a.toLaunch e 0).chi rear) ∧
      (∀ i ∈ strip, (comparison a 2).chi i = frame e ((beam a.toLaunch e 1).chi i)) ∧
      (∀ D, wide D → CrossingResult a D) := by
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,p,h⟩ := (pos.and weakBand).exists
  obtain ⟨l,m,n⟩ := aperture (sampleProbe e)
  refine ⟨e,p,l,m,?_,h⟩
  intro i hi
  rw [comparison,dry]
  exact n i hi

end DentOptics
