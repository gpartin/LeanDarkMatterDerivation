/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.SheetResult

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open LeanEinstein.Stage2 V37WeakSourceBalance
open scoped LeanEinstein.Stage2

/-- Apply the same static clock estimator as in V1, even though its original
weak-source calibration need not extend to this periodic background. -/
def observedSheet (s : Duo) (i : Site) := 1 - clock s i / (χref/19)

def profileRead (d : ProfileData) (x : ℤ) := 1 - level d x / χref

theorem profile_eq (d : ProfileData) (t : ℝ) :
    observedSheet (mid d t) = fun i => profileRead d (i 0) := by
  funext i
  have pos : 0 < level d (i 0) := by
    unfold level
    split
    · exact d.inside
    · exact d.inside.trans d.deep
  have eq : clock (mid d t) i = level d (i 0)/19 := by
    change Real.sqrt (density (cz ((mid d t).c i))) / 19 = _
    rw [den_c,cMass,Real.sqrt_sq pos.le]
  rw [observedSheet,eq,profileRead]
  ring

/-- Exact opposite estimates in a two-plane period. -/
theorem paired (d : ProfileData) (t : ℝ) :
    Inference.decode (observedSheet (mid d t)) O +
    Inference.decode (observedSheet (mid d t)) R = 0 := by
  rw [profile_eq]
  generalize hf : profileRead d = f
  have a : f (-1) = f 1 := by subst f; rfl
  have b : f 2 = f 0 := by subst f; rfl
  norm_num [Inference.decode,FlatClock.L,radialLaplacian,normalizedWeight,
    Fin.sum_univ_succ,R,O,nb,infiniteGeometry,c19Coord,c19Weight,a,b]
  ring

theorem local_shift_with_cancellation (N : ℕ) :
    ∃ t, SheetWitness (N+3) t ∧
      Inference.decode (observedSheet (mid exampleData t)) O +
      Inference.decode (observedSheet (mid exampleData t)) R = 0 := by
  obtain ⟨t,q⟩ := existence N
  exact ⟨t,q,paired _ _⟩


end Dent.Sheets
