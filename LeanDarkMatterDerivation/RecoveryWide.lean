/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RecoverySmall

noncomputable section
namespace Dent.Recovery
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Dent.Late (inside inc outer)

/-- Bounds at every site after one update. -/
theorem initial_bounds (r : ℕ) {d : ℝ} (p : 0 < d) (q : d ≤ 1) (i : Site) :
    (0 ≤ depth r d 2 i ∧ depth r d 2 i ≤ d) ∧
    (inside r i → 86/100*d ≤ depth r d 2 i) := by
  have k := Point.Nbounds (i := i) (f := initial r d) (b := d) (by
    intro j;unfold initial;split <;> constructor <;> linarith)
  rw [restart r d 0,show depth r d 0 = initial r d from rfl,
    show depth r d (0+1) = initial r d from rfl]
  by_cases g : inside r i
  · have t := weak_push p q p.le le_rfl
    rw [show initial r d i = d from ite_eq_left g]
    exact ⟨⟨by linarith,by linarith⟩,fun _ => by linarith⟩
  · rw [show initial r d i = 0 from ite_eq_right g,show push 0 = 0 by norm_num [push]]
    exact ⟨⟨by linarith,by linarith⟩,fun b => (g b).elim⟩

theorem initial_id (r d) : depth r d 1 = initial r d := rfl
attribute [local irreducible] depth push Point.N
set_option maxHeartbeats 400000 in
theorem early (r : ℕ) (w : 1 ≤ r) {d : ℝ} (p : 0 < d) (q : d ≤ 1) :
    ∀ j ≤ 3, ¬reached r d j := by
  have a (i) := initial_bounds r p q i
  have z := weak_push p q p.le le_rfl
  have y : depth r d 2 O = d - push d := by
    rw [center r d 1 w,bulk,bulk,bulk];ring
  have b (i : Site) (t : inside r i) : 59/100*d ≤ depth r d 3 i ∧ depth r d 3 i ≤ d := by
    have x := (a i).2 t
    have g := (a i).1
    have h := weak_push p q g.1 g.2
    have v := Point.Nbounds (f := depth r d 2) (i := i) fun j => (a (nb i j)).1
    rw [restart r d 1,initial_id,initial,ite_eq_left t]
    norm_num only [Nat.reduceAdd]
    constructor <;> linarith only [x,g,h,v,p]
  have c := b O (origin r)
  have boost : 86/100*d ≤ depth r d 3 O := by
    have k := Point.Nbounds (f := depth r d 2) (i := O) fun j => (a _).1
    have t := weak_push p q (a O).1.1 (a O).1.2
    rw [restart r d 1,initial_id,initial,ite_eq_left (origin r)]
    norm_num only [Nat.reduceAdd]
    linarith only [y,z,p,k,t]
  have m := Point.Nbounds (f := depth r d 3) (i := O) (b := d) (by
    intro j
    have h := b _ (inc (outer (origin 0) j) w)
    exact ⟨by linarith only [h,p],h.2⟩)
  have g := weak_push p q (show 0 ≤ depth r d 3 O by linarith only [c,p]) c.2
  have lo : d/2 < depth r d 4 O := by rw [restart r d 2];norm_num only [Nat.reduceAdd];linarith only [y,z,p,q,c,m,g,boost]
  have hi : depth r d 4 O ≤ 19 := by rw [restart r d 2];norm_num only [Nat.reduceAdd];linarith only [y,z,p,q,c,m,g,boost]
  intro j hj
  interval_cases j
  · apply before <;> rw [center r d 0 (by omega),bulk] <;> linarith
  · apply before <;> norm_num only [Nat.reduceAdd] <;> linarith only [y,z,p,q]
  · apply before <;> norm_num only [Nat.reduceAdd] <;> linarith only [c,p,q]
  · apply before <;> norm_num only [Nat.reduceAdd] <;> assumption

end Dent.Recovery
