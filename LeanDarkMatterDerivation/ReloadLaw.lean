/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RecoveryExterior

noncomputable section
namespace Dent.Reload
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (EqualAt clip tick_eq inward)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.Ring.Return G

def cloud (x : ℤ) : ℂ := if x = 0 then 1 else if x = -1 then I else 0
def input (s : Bool) : Bands := {start false with p := if s then cloud else fun _ => 0}

/-- Only the older carrier is selected by backward substitution. -/
def older (s : Bool) : Bands := {Rows.old with p := (forward 0 Rows.old (input s)).p}
def pre (s : Bool) := bands 0 (older s) (input s)
def node (s : Bool) : Bands := {forward 0 Rows.old (input s) with p := fun _ => 0}
def back (s : Bool) := forward 0 (input true) (node s)
def lineAt (s : Bool) := bands 0 (node s) (back s)
def scene (d : ℕ) (s : Bool) := trial d moving (node s) (back s)
def past (d : ℕ) (s : Bool) := trial d moving (older s) (input s)

theorem released (s : Bool) : pre s 2 = node s := by
  have a : (pre s 2).p = fun _ => 0 := by
    funext x
    simp only [pre,bands,forward,older,Rows.old]
    ring
  exact congrArg (fun p => {node s with p := p}) a

theorem restored (s : Bool) : (back s).p = -cloud := by
  funext x
  simp [back,forward,node,input,Rows.kick,line,sides,wt]

theorem same_pair (s : Bool) :
    (node s).p = 0 ∧ (node s).u = (node false).u ∧
    (back s).p = -cloud ∧ (back s).u = (back false).u :=
  ⟨rfl,rfl,restored s,rfl⟩

theorem original (s : Bool) :
    (pre s 3).a = (back s).a ∧ (pre s 3).b = (back s).b ∧
    (pre s 3).u = (back s).u := by
  change (forward 0 (input s) (pre s 2)).a = _ ∧
    (forward 0 (input s) (pre s 2)).b = _ ∧ (forward 0 (input s) (pre s 2)).u = _
  rw [released]; exact ⟨rfl,rfl,rfl⟩

theorem shift (n) : pre true (n+2) = lineAt true n := by
  induction n using Nat.twoStepInduction with
  | zero => exact released true
  | one =>
    change forward 0 (input true) (pre true 2) = back true
    rw [released];rfl
  | more n l m =>
    change forward 0 (pre true (n+2)) (pre true (n+1+2)) =
      forward 0 (lineAt true n) (lineAt true (n+1))
    rw [l,m]

theorem link (d n) {r i} (b : r+(n+2) ≤ d) (a : inside r i) :
    EqualAt (past d true (n+2)) (scene d true n) i := by
  have x : EqualAt (past d true (n+2)) (weave moving (pre true (n+2))) i :=
    core d moving _ _ _ b a
  have y : EqualAt (scene d true n) (weave moving (lineAt true n)) i :=
    core d moving _ _ _ (by omega) a
  rw [shift] at x
  exact ⟨x.1.trans y.1.symm,x.2.1.trans y.2.1.symm,x.2.2.trans y.2.2.symm⟩

theorem law_free (d s) :
    Stage1.FreelyEvolves h (fun n => fields (past d s n)) ∧
    Stage1.FreelyEvolves h (fun n => fields (scene d s n)) :=
  ⟨law d moving _ _,law d moving _ _⟩

theorem isolated (d s n) {r i} (b : r+n ≤ d) (a : inside r i) :
    (wt ((scene d s n).p i):ℂ)*(scene d s n).u i = 0 ∧
    right (scene d s n) i = ap (probe (scene d s n)) i :=
  (separate d moving _ _ n b a).2.2

theorem focus (s : Bool) :
    (older true).a = (input s).a ∧ (older true).b = (input s).b ∧
    (older true).p 1 = 4/361 ∧ (input true).p 1 = 0 ∧
    wt ((older true).p 0) < wt ((input true).p 0) := by
  refine ⟨rfl,rfl,?_,rfl,?_⟩ <;>
    norm_num [older,forward,Rows.kick,Rows.old,input,Rows.start,cloud,h,line,sides,wt,
      Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]

end Dent.Reload
