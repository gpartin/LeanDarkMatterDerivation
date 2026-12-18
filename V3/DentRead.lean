import DentPairField
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


def delayedPlane (a : Probe) (d : ℝ) (n : ℕ) : Layer := fun i =>
  if depth i = 0 then tag a d n i else 0

theorem onScreen (a : Probe) (d : ℝ) :
    delayedPlane a d 3 = front (delayedAmp a) := by
  funext i
  by_cases h : depth i = 0
  · simp [delayedPlane,h,taggedArrival a d i h]
  · have k : i ∉ strip := fun e => h (stripZero i e)
    simp [delayedPlane,h,front,k]

def changeAt (a : Probe) (d b : ℝ) (i : CubicSite) :=
  Wave.tick^2 * (well ((train a d 3).chi i) - well ((train a b 3).chi i)) * delayedAmp a

theorem delayedDifference (a : Probe) (d b : ℝ) (i : CubicSite) :
    delayedPlane a d 4 i - delayedPlane a b 4 i =
    if i ∈ strip then (changeAt a d b i : ℂ) else 0 := by
  by_cases h : depth i = 0
  · simp only [delayedPlane,h,ite_true,response,taggedArrival a b i h]
    by_cases k : i ∈ strip <;> simp [front,k,changeAt]
  · have k : i ∉ strip := fun e => h (stripZero i e)
    simp [delayedPlane,h,k]

def secondRead (a : Probe) (d : ℝ) (D : Patch) :=
  projection crossAxis D (delayedPlane a d 3) (delayedPlane a d 4)

theorem secondLaw (a : Probe) (d b : ℝ) (D : Patch) (hd : wide D) :
    secondRead a d D - secondRead a b D =
      delayedAmp a * changeAt a d b O := by
  let g := fun i => delayedPlane a d 4 i - delayedPlane a b 4 i
  let f := spot O (changeAt a d b O)
  have far0 : changeAt a d b far = 0 := by simp [changeAt,farEqual a d b]
  have mir (i) : g (reflectX i) - f (reflectX i) = g i - f i := by
    simp only [g,delayedDifference,reflectRow]
    by_cases h : i ∈ strip
    · simp only [h,ite_true]
      simp only [strip,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;>
        simp [show reflectX O = far by decide,show reflectX R = R by decide,
          show reflectX far = O by decide,far0,f,spot,show far ≠ O by decide]
    · have u : i ≠ O := by rintro rfl; exact h (by simp [strip])
      have v : reflectX i ≠ O := by
        intro k; apply h; rw [← reflectRow,k]; simp [strip]
      simp [h,f,spot,u,v]
  have eq : projection crossAxis D (front (delayedAmp a)) g =
      projection crossAxis D (front (delayedAmp a)) f := by
    apply sub_eq_zero.mp
    rw [projectSub]
    exact symmetricZero _ D hd _ mir
  rw [secondRead,secondRead,onScreen,onScreen,projectSub,eq]
  unfold f
  rw [outgoing _ _ _ _ hd (by intro e; simp [crossAxis,c19_reverse_coord])]
  norm_num [crossAxis,c19Coord]

end DentOptics
