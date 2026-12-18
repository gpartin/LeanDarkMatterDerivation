import DentResult
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

open Filter Topology

/-- Comparing the polarization at fixed raw axial depression is intensity dependent. -/
theorem signedImpulse (a : Probe) (D : Patch) (hd : wide D) :
    signal D crossAxis (actual a) 2 - signal D crossAxis (comparison a) 2 =
      (3 * a.amp^2 / 19^10) * (361 - (a.amp^2 + (19-depthDrop)^2))^5 := by
  rw [actual,comparison,(components a _ _ (wet a) D hd).2.2.1,
    (components a _ _ (dry a) D hd).2.2.1,gain,gain,atRadius,rate,show Wave.tick = 1/19 by rfl]
  ring

theorem towardIff (a : Probe) (D : Patch) (hd : wide D) :
    signal D crossAxis (comparison a) 2 < signal D crossAxis (actual a) 2 ↔
    a.amp^2 + (19-depthDrop)^2 < 361 := by
  have p : 0 < 3 * a.amp^2 / 19^10 := by
    have := sq_pos_of_ne_zero a.lit
    positivity
  rw [← sub_pos,signedImpulse _ _ hd,mul_pos_iff_of_pos_left p]
  have h := (show Odd 5 by decide).strictMono_pow.lt_iff_lt
    (a := (0:ℝ)) (b := 361 - (a.amp^2 + (19-depthDrop)^2))
  simpa only [zero_pow (by decide : 5 ≠ 0),sub_pos] using h

def bright (e : ℝ) : Probe :=
  ⟨⟨2,Real.sqrt 357,by rw [Real.sq_sqrt (by norm_num)]; norm_num,
    by norm_num,by positivity⟩, e⟩

/-- Same source profile, different probe. The initial forward sign is preserved,
but the total density at O now exceeds 361. -/
theorem reversal : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ D, wide D →
    let a := bright e
    0 < signal D along (actual a) 1 ∧
    signal D crossAxis (actual a) 1 = 0 ∧
    signal D crossAxis (actual a) 2 < signal D crossAxis (comparison a) 2 ∧
    ∀ i, material (actual a) i = material (comparison a) i := by
  filter_upwards [examples] with e he
  intro D hd
  dsimp only
  obtain ⟨s,u,_,_⟩ := components _ _ _ (wet (bright e)) D hd
  refine ⟨?_,s,?_,?_⟩
  · rw [actual,u]
    have h : 0 < Real.cos (angle e) := by
      simpa [backAmp,Wave.carrier,Wave.profile,mode,sampleProbe,exampleLaunch] using he.2
    simp [backAmp,Wave.carrier,Wave.profile,mode,bright]
    positivity
  · rw [← sub_neg,signedImpulse _ _ hd]
    norm_num [bright,depthDrop]
  · intro i
    rw [actual,comparison,ordinary _ _ _ (wet _),ordinary _ _ _ (dry _)]

end DentOptics
