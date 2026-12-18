import DentBridge
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

/-- The non-spring part of the native transverse acceleration per amplitude. -/
def rate (a d : ℝ) := - (3 * (a^2 + (19-d)^2 - 361)^5 / 19^8)
def gain (a : Probe) (d : ℝ) := rate a.amp d - rate a.amp (baseDrop a)

theorem positiveGain (a : Probe) (d : ℝ) (lo : baseDrop a < d) (hi : d < 19) :
    0 < gain a d := by
  unfold gain rate
  apply sub_pos.mpr
  apply neg_lt_neg
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply (show Odd 5 by decide).strictMono_pow
  nlinarith [mul_pos (sub_pos.mpr lo) (sub_pos.mpr hi)]

theorem emptyForce (q : Q) (i : CubicSite) (p : q.psi i = c3Zero) :
    Carrier.forcing q i = ((-(3*(density (q.chi i)-361)^5/19^8) : ℝ) : ℂ)*q.chi i 0 := by
  simp [Carrier.forcing,onC,p,adj,c3Zero,density]

theorem forceSplit (a : Probe) (d : ℝ) (i : CubicSite) :
    Carrier.forcing (snapshot a d) i =
      (rate a.amp (baseDrop a) : ℂ) * front a.amp i + spot O (gain a d*a.amp) i := by
  rw [emptyForce _ _ rfl]
  by_cases hi : i = O
  · subst i
    simp [snapshot,layer,front,strip,spot,density,Fin.sum_univ_succ,
      Complex.normSq_apply,gain,rate]
    ring
  · by_cases h : i ∈ strip <;>
      simp [snapshot,layer,hi,front,h,spot,background,baseDrop,density,Fin.sum_univ_succ,
        Complex.normSq_apply,rate]
    left; ring

def outWave (a : Probe) (d : ℝ) : Layer := fun i =>
  (advance Wave.tick (incident a) (snapshot a d)).chi i 0

theorem oneStep (a : Probe) (d : ℝ) (i : CubicSite) :
    outWave a d i = 2*front a.amp i - spot rear (backAmp a) i + (Wave.tick:ℂ)^2 *
      (Carrier.forcing (snapshot a d) i + 2*bonds i (front a.amp)) := by
  simp only [outWave,advance,advanceRow,Carrier.kickSplit]
  rfl

theorem impulse (a : Probe) (d : ℝ) (i : CubicSite) (e : C19Neighbor) :
    bracket (front a.amp) (outWave a d) i e =
      bracket (spot rear (backAmp a)) (front a.amp) i e +
      Wave.tick^2 * (bracket (front a.amp) (spot O (gain a d*a.amp)) i e +
        2*bracket (front a.amp) (fun l => bonds l (front a.amp)) i e) := by
  simp [bracket,oneStep,forceSplit,dotR,Complex.mul_re,Complex.mul_im,pow_two]
  ring

end DentOptics
