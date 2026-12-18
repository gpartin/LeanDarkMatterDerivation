import DentBridge
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

open Filter Topology
def frame (e : ℝ) (u : C3) : C3 :=
  let φ := Wave.phaseStep direction e
  ![(⟨Real.cos φ, Real.sin φ⟩ : ℂ) * u 0, u 1, u 2]

theorem phaseFrame (a : Probe) (i : CubicSite) (n : ℕ) :
    frame a.k ((beam a.toLaunch a.k n).chi i) =
      Wave.carrier (mode a.toLaunch)
        (LeanDirac.latticePhase (Wave.scale a.k direction) i -
          n*Wave.phaseStep direction a.k + Wave.phaseStep direction a.k) := by
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp [frame,beam,Wave.history,Wave.carrier,Wave.profile,Wave.tangent,mode,
      Real.cos_add,Real.sin_add,Complex.mul_re,Complex.mul_im] <;> ring

theorem aperture (a : Probe) :
    Stage1.FreelyEvolves Wave.tick (beam a.toLaunch a.k) ∧
    (incident a).chi rear = frame a.k ((beam a.toLaunch a.k 0).chi rear) ∧
    ∀ i ∈ strip, (snapshot a (baseDrop a)).chi i =
      frame a.k ((beam a.toLaunch a.k 1).chi i) := by
  refine ⟨Wave.native_wave _ _, ?_, ?_⟩
  · rw [phaseFrame, show LeanDirac.latticePhase (Wave.scale a.k direction) rear = -2*a.k by
      norm_num [LeanDirac.latticePhase,Wave.scale,LightDeflection.Dynamic.direction,Fin.sum_univ_succ,
        rear,R,Dent.R,Dent.nb,Dent.O,nb,infiniteGeometry,c19Coord]; ring]
    rw [Nat.cast_zero,zero_mul,sub_zero,show -2*a.k+Wave.phaseStep direction a.k = angle a.k by
      unfold angle; ring]
    funext j
    fin_cases j <;> apply Complex.ext <;>
      simp [incident,spot,backAmp,Wave.carrier,Wave.profile,Wave.tangent,mode]
  · intro i hi
    have k : LeanDirac.latticePhase (Wave.scale a.k direction) i = 0 := by
      simp only [strip,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;>
        norm_num [LeanDirac.latticePhase,Wave.scale,LightDeflection.Dynamic.direction,Fin.sum_univ_succ,
          far,O,R,Dent.R,Dent.nb,Dent.O,nb,infiniteGeometry,c19Coord]
    rw [phaseFrame,k,Nat.cast_one,one_mul,sub_add_cancel]
    funext j
    fin_cases j <;> apply Complex.ext <;>
      simp [snapshot,layer,background,front,hi,baseDrop,Wave.carrier,Wave.profile,
        Wave.tangent,mode]

def sampleProbe (e : ℝ) : Probe := ⟨exampleLaunch,e⟩

theorem examples : ∀ᶠ e : ℝ in 𝓝[>] 0,
    baseDrop (sampleProbe e) < depthDrop ∧ 0 < (backAmp (sampleProbe e)).re := by
  have c : ContinuousAt (fun e => Real.cos (angle e)) 0 :=
    Real.continuous_cos.continuousAt.comp
      ((Wave.phase_derivative direction).continuousAt.sub (by fun_prop))
  have p : 0 < Real.cos (angle 0) := by simp [angle,Wave.phaseStep]
  filter_upwards [(c.eventually (lt_mem_nhds p)).filter_mono nhdsWithin_le_nhds] with e he
  constructor
  · change 19 - Real.sqrt 360 < 409/6859
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 360 by norm_num),Real.sqrt_nonneg 360]
  · simpa [backAmp,Wave.carrier,Wave.profile,mode,sampleProbe,exampleLaunch] using he

end DentOptics
