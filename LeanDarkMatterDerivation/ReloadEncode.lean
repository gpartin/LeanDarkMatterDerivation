/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadLaw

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

def maskP (s : Bool) (x : ℤ) : G :=
  if s then if x=0 then one else if x = -1 then ⟨0,1⟩ else zero else zero
def launchN (s : Bool) : Coeff := {seed false with p := maskP s}

theorem starts (s) : Rep 1 (launchN s) (input s) := by
  have q := (init false).2
  refine ⟨?_,q.u,q.a,q.b⟩
  intro x
  cases s <;> simp [launchN,maskP,input,cloud,val_eq,zero,one]
  split_ifs <;> simp_all

def atNode (s : Bool) : Coeff := {Rows.next 1 0 firstN (launchN s) with p := fun _ => zero}
theorem node_ok (s) : Rep (base 1) (atNode s) (node s) := by
  have z := (advance (init false).1 (starts s) 0).2
  norm_num only [Int.cast_zero] at z
  exact ⟨fun x => by simp [atNode,zero,val_eq,node],z.u,z.a,z.b⟩

def atBack (s) := Rows.next (base 1) 0 (liftC 1 (launchN true)) (atNode s)
theorem back_ok (s) : Rep (base 2) (atBack s) (back s) := by
  have z := (advance (init false).1 (starts true) 0).1
  have v := (advance z (node_ok s) 0).2
  rw [Int.cast_zero] at v
  exact v

def table (s : Bool) : ℕ → Coeff × Coeff
  | 0 => (liftC (base 1) (atNode s),atBack s)
  | n+1 => let y := table s n
           (liftC (base (n+2)) y.2,Rows.next (base (n+2)) 0 y.1 y.2)

theorem table_ok (s n) :
    Rep (base (n+2)) (table s n).1 (lineAt s n) ∧
    Rep (base (n+2)) (table s n).2 (lineAt s (n+1)) := by
  induction n with
  | zero => exact ⟨(advance (node_ok s) (node_ok s) 0).1,back_ok s⟩
  | succ n ih =>
    have z := advance ih.1 ih.2 0
    rw [Int.cast_zero] at z
    exact z

def point (s : Bool) : ℕ → Coeff
  | 0 => atNode s
  | n+1 => (table s n).2
theorem point_ok (s n) : Rep (base (n+1)) (point s n) (lineAt s n) := by
  cases n with
  | zero => exact node_ok s
  | succ n => exact (table_ok s n).2
def beam (s n) (x : ℤ) := ((point s n).b x).mul ((point s n).u x)
def readN (s n) := -(((beam s n 2).bar.mul (beam s n 1)).y)
def delta (n : ℕ) (x : ℤ) (odd : Bool) :=
  let v := fun s => if odd then (point s n).b x else (point s n).a x
  (v false).mag - (v true).mag

end Dent.Reload
