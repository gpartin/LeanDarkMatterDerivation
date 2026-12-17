/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Budget2

noncomputable section
namespace Dent.Inference.Region
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter V37WeakSourceBalance
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology


/-- Native exterior area from the actual embedded fields. -/
def oriented (x : Slice) i := wedge ((state x).chi i) ((state x).psi i)

theorem aligned_area (x : Slice) i : oriented x i = c3Zero := by
  funext l; fin_cases l <;> simp [oriented,state,cz,wedge,c3Zero]

/-- Every aligned launch has exactly constant phase charge in every region. -/
theorem no_flow (x y : Slice) (A : Patch) (n : ℕ) :
    ∑ i ∈ A, charge (stream x y n) (stream x y (n+1)) i =
    ∑ i ∈ A, charge x y i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t : stream x y (n+2) = advance (stream x y n) (stream x y (n+1)) := by rw [stream]
    rw [← ih]
    exact Finset.sum_congr rfl fun i _ => by rw [t,tick_conservation]

def whole (A : Patch) (q s : ℝ) :=
  stream (⟨fun i => prevP q (if i ∈ A then s else 0),fun _ => r*star z⟩)
    (⟨fun i => P * boost q (if i ∈ A then s else 0),fun _ => r⟩)

theorem shared (A : Patch) (q s) (i : Dent.Site) :
    (whole A q s 2).c i = (after q (if i ∈ A then s else 0)).c O ∧
    (whole A q s 2).p i = P * wave := by
  let t := if i ∈ A then s else 0
  have m := release q t
  have c := congrArg (fun u => u.c O) m
  have p := congrArg (fun u => u.p O) m
  have eq (j) : lap (fun _ => (r:ℂ)) j = 0 := by simp [lap,scalarC19Laplacian]
  simp only [path,stream,advance,pre,hit,after,mark,ite_true,eq] at c p
  simp only [whole,stream,advance,after,mark,ite_true,eq]
  exact ⟨c,p⟩

def collectiveRead (A : Patch) (q s : ℝ) i :=
  1 - V37CycleClockLoad.clock (state (whole A q s 2)) i / (χref/19)

theorem uniform_patch (A : Patch) (q s) (i) :
    collectiveRead A q s i = if i ∈ A then observed q s O else 0 := by
  have e : collectiveRead A q s i = observed q (if i ∈ A then s else 0) O := by
    unfold collectiveRead observed
    rw [release]
    change 1 - Real.sqrt (density (cz _))/19/_ = 1 - Real.sqrt (density (cz _))/19/_
    rw [(shared A q s i).1]
  rw [e]
  split
  · rfl
  · simp [read,mark,shift0,ratio]

theorem uniform_flux (q s) :
    enclosed ball (collectiveRead ball q s) = 2*D*240*observed q s O := by
  rw [emitted _ (fun i hi => by rw [uniform_patch,ite_eq_right hi])]
  simp only [uniform_patch,member,ite_true]
  norm_num [Fin.sum_univ_succ]
  ring

theorem many_sites :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      Stage1.FreelyEvolves h (fun n => state (whole ball 5 s n)) ∧
      (∀ i ∈ ball, 0 < collectiveRead ball 5 s i) ∧
      0 < enclosed ball (collectiveRead ball 5 s) ∧
      enclosed (extended ball) (collectiveRead ball 5 s) = 0 := by
  filter_upwards [residual_clock_bias] with s m
  refine ⟨free_stream _ _,fun i hi => ?_,?_,closed _ _ (fun i hi => ?_)⟩
  · rw [uniform_patch,ite_eq_left hi];exact m.dent
  · rw [uniform_flux]; exact mul_pos (mul_pos (mul_pos (by norm_num) background_interior.2.1)
      (by norm_num)) m.dent
  · rw [uniform_patch,ite_eq_right hi]

end Dent.Inference.Region
