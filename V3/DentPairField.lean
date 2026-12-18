import DentTag
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


theorem axialSum (a : Probe) (d : ℝ) :
    bonds O (fun j => (pairTwo a d).chi j 2) = 24*d - 3*(baseDrop a:ℂ) := by
  have u : ∀ e, trailing (nb O e) ↔ e = 14 := by unfold trailing; decide
  have k : ∀ e, nb O e ≠ O := by decide
  have m (e) : (pairTwo a d).chi (nb O e) 2 =
      (19:ℂ) - (if e = 0 then (baseDrop a:ℂ) else 0) -
        (if e = 14 then (baseDrop a:ℂ) else 0) := by
    by_cases v : e = 0 <;> by_cases z : e = 14 <;>
      simp [pairTwo,u,k,snapshot,layer,background,fromOrigin,baseDrop,v,z]
  have t : ∑ e : C19Neighbor, (c19Weight e:ℂ) = 24 := by exact_mod_cast Carrier.total
  have b : (pairTwo a d).chi O 2 = 19 - (d:ℂ) := by
    simp [pairTwo,clean O (by decide),snapshot,layer]
  simp only [bonds,m,b,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,t]
  norm_num [c19Weight]
  ring

def lateral (a : Probe) (d : ℝ) := (678 + rate a.amp d)*a.amp/361
def axial (a : Probe) (d : ℝ) := 19-2*d +
  (rate a.amp d * (19-d) + 2*(24*d - 3*baseDrop a))/361

theorem centreTrain (a : Probe) (d : ℝ) :
    (train a d 3).chi O = ![(lateral a d:ℂ), (delayedAmp a:ℂ), (axial a d:ℂ)] := by
  have z : (pairTwo a d).chi O = ![(a.amp:ℂ),0,(19:ℂ)-d] := by
    simp [pairTwo,clean O (by decide),snapshot,layer,front,strip]
  have v : (pairOne a).chi O = quiet := by
    simp [pairOne,show O ≠ back rear by decide,incident,spot,rearNe,quiet]
  have w : well ((pairTwo a d).chi O) = rate a.amp d := by
    rw [z]
    simp [well,rate,density,Fin.sum_univ_succ,Complex.normSq_apply]
    ring
  have u : (fun j => (pairTwo a d).chi j 0) = front a.amp := by
    funext j
    by_cases k : trailing j
    · have t : j ∉ strip := fun h => by have := stripZero j h; have := separation j k; omega
      simp [pairTwo,k,front,t]
    · simp [pairTwo,k,snapshot,layer]
  funext j
  fin_cases j
  · change (train a d 3).chi O 0 = (lateral a d:ℂ)
    rw [trainStep,u,weightsAtO,w,z,v]
    norm_num [quiet,lateral,show Wave.tick = 1/19 by rfl]; ring
  · change tag a d 3 O = (delayedAmp a:ℂ)
    rw [taggedArrival _ _ _ (by decide)]; simp [front,strip]
  · change (train a d 3).chi O 2 = (axial a d:ℂ)
    rw [trainStep,axialSum,w,z,v]
    norm_num [quiet,axial,show Wave.tick = 1/19 by rfl]; ring

theorem farEqual (a : Probe) (d b : ℝ) :
    (train a d 3).chi far = (train a b 3).chi far := by
  have k (i) (h : i ≠ O) : (pairTwo a d).chi i = (pairTwo a b).chi i := by
    simp [pairTwo,snapshot,layer,h]
  have f : ∀ e, nb far e ≠ O := by decide
  funext j
  rw [trainStep,trainStep]
  simp only [bonds,k far (by decide),fun e => k _ (f e)]

end DentOptics
