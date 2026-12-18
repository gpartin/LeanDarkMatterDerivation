import DentHeading
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


theorem frontAtThree (a : Probe) (d : ℝ) (q : History) (s : Passage a d q) (i : CubicSite) :
    Carrier.amp q 3 i = outWave a d i := by
  rw [Carrier.amp,forced s.free 1,s.prev,s.hit]
  rfl

theorem equalOff (a : Probe) (i : CubicSite) (hi : i ≠ O) :
    Carrier.amp (actual a) 3 i = Carrier.amp (comparison a) 3 i := by
  rw [frontAtThree _ _ _ (actualPass a),frontAtThree _ _ _ (controlPass a)]
  simp [oneStep,forceSplit,spot,hi]

theorem weightsAtO (a : ℝ) : bonds O (front a) = -22*a := by
  have f : ∀ d, front a (nb O d) = if d = 0 then (a:ℂ) else 0 := by
    intro d; simp [front,fromOrigin]
  have t : ∑ d : C19Neighbor, (c19Weight d:ℂ) = 24 := by exact_mod_cast Carrier.total
  simp only [bonds,f,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,t]
  simp [front,strip,c19Weight]
  ring

theorem contactOut (a : Probe) (d : ℝ) (q : History) (s : Passage a d q) :
    Carrier.amp q 3 O = (((678 + gain a d) * a.amp / 361 : ℝ) : ℂ) := by
  rw [frontAtThree _ _ _ s,oneStep,forceSplit,weightsAtO,atRadius]
  norm_num [spot,rearNe,front,strip,show Wave.tick = 1/19 by rfl]
  ring

def residue (a : Probe) :=
  (Complex.normSq (Carrier.amp (actual a) 3 O) -
   Complex.normSq (Carrier.amp (comparison a) 3 O))/4

theorem residuePos (a : Probe) (h : baseDrop a < depthDrop) : 0 < residue a := by
  have g := positiveGain a _ h (by norm_num [depthDrop])
  have z : gain a (baseDrop a) = 0 := sub_self _
  rw [residue,contactOut _ _ _ (actualPass a),contactOut _ _ _ (controlPass a),z]
  simp only [Complex.normSq_ofReal]
  have p : 0 < gain a depthDrop * (1356 + gain a depthDrop) * a.amp^2 / 521284 :=
    by have := sq_pos_of_ne_zero a.lit; positivity
  linarith only [p]

end DentOptics
