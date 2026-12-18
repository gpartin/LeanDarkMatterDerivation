import DentLag
import DentGain
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

variable {a : Probe} {d : ℝ} {q : History}

theorem Passage.atOrigin (s : Passage a d q) (n : ℕ) :
    (q (n+2)).chi (nose O n) =
      ![((attenuation n * a.amp:ℝ):ℂ),0,19 - ((attenuation n*d:ℝ):ℂ)] := by
  funext k
  rw [(s.tip n O (by decide)).2]
  fin_cases k <;> simp [snapshot,layer,quiet,front,strip]
  ring

theorem Passage.tipForce (s : Passage a d q) (n : ℕ) :
    Carrier.forcing (q (n+2)) (nose O n) =
      ((scaledRate a d n * (attenuation n*a.amp):ℝ):ℂ) := by
  rw [emptyForce _ _ (s.tip n O (by decide)).1,s.atOrigin]
  simp [density,Fin.sum_univ_succ,Complex.normSq_apply,scaledRate,rate]
  left; ring

theorem diffAt (a : Probe) (n : ℕ) (i : CubicSite) (hi : depth i = 0) :
    (Wave.tick:ℂ)^2 * driveDiff a n (nose i n) =
      spot O (incrementAt a n * (attenuation n*a.amp) : ℝ) i := by
  by_cases h : i = O
  · subst i
    rw [driveDiff,(actualPass a).tipForce,(controlPass a).tipForce]
    simp [spot,incrementAt]; ring
  have e : (actual a (n+2)).chi (nose i n) =
      (comparison a (n+2)).chi (nose i n) := by
    funext k
    rw [((actualPass a).tip n i hi).2,((controlPass a).tip n i hi).2]
    simp [snapshot,layer,h]
  rw [driveDiff,emptyForce _ _ ((actualPass a).tip n i hi).1,
    emptyForce _ _ ((controlPass a).tip n i hi).1,e,sub_self,mul_zero]
  simp [spot,h]

/-- At arbitrary depth the first transverse difference is confined to one ray. -/
theorem echo (a : Probe) (n : ℕ) (i : CubicSite) (hi : depth i = 0) :
    contrastAt a (n+1) (nose i n) =
      spot O (memory a n * (attenuation n*a.amp) : ℝ) i := by
  induction n with
  | zero =>
    have u : depth (nose i 0) = 2*(0:ℤ) := by simp [atDepth,hi]
    rw [lagStep a 0 _ u,oneLate a 0 _ u,diffAt a 0 i hi]
    simp [memory]
  | succ n ih =>
    have u : depth (nose i (n+1)) = 2*((n+1:ℕ):ℤ) := by rw [atDepth,hi,zero_add]
    rw [lagStep a (n+1) _ u,oneLate a (n+1) _ u,diffAt a (n+1) i hi]
    change _ + _ * contrastAt a (n+1) (back (nose i (n+1))) = _
    rw [nextNose,unwind,ih,memoryStep]
    by_cases h : i = O <;> simp [spot,h,attenuation,pow_succ]
    ring

end DentOptics
