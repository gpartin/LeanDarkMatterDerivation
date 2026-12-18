/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowArithmetic

import LeanDarkMatterDerivation.RowLaunch

noncomputable section
namespace Dent.Rows
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (Pattern standing travel EqualAt clip tick_eq record inward bond_same)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

open Dent.Ring.Return G
open Dent.Compact (spot pair)

structure Coeff where
  p : GP
  u : GP
  a : GP
  b : GP

structure Rep (m : ℤ) (q : Coeff) (v : Bands) : Prop where
  p : E m q.p v.p
  u : E m q.u v.u
  a : E m q.a v.a
  b : E m q.b v.b

def liftC (m : ℤ) (v : Coeff) : Coeff :=
  let up := fun p : GP => fun x => scale (linear m) (p x)
  ⟨up v.p,up v.u,up v.a,up v.b⟩

def next (m k : ℤ) (v w : Coeff) : Coeff :=
  ⟨nextP m k v.p w.p w.a,nextP m 2 v.u w.u w.b,
    nextC m k v.a w.p w.a w.b,nextC m 2 v.b w.u w.b w.a⟩

theorem advance {m v w V W} (r : Rep m V v) (s : Rep m W w) (k : ℤ) :
    Rep (denominator m) (liftC m W) w ∧
    Rep (denominator m) (next m k V W) (forward k v w) := by
  constructor
  · exact ⟨fun x => WakeTest.Budget.rescale (s.p x),fun x => WakeTest.Budget.rescale (s.u x),
      fun x => WakeTest.Budget.rescale (s.a x),fun x => WakeTest.Budget.rescale (s.b x)⟩
  · have q := p_ok r.u s.u s.b 2
    have t := c_ok r.b s.u s.b s.a 2
    norm_num only [Int.cast_ofNat] at q t
    exact ⟨p_ok r.p s.p s.a k,q,c_ok r.a s.p s.a s.b k,t⟩

def level : GP := fun _ => ⟨19,0⟩
def firstN : Coeff :=
  ⟨fun _ => zero,fun x => if x=1 ∨ x=2 then spin else zero,level,level⟩
def seed (s : Bool) : Coeff :=
  ⟨fun x => if s ∧ x=0 then one else zero,fun x => if x=1 ∨ x=2 then one else zero,level,level⟩

theorem init (s : Bool) : Rep 1 firstN old ∧ Rep 1 (seed s) (start s) := by
  constructor <;> constructor <;> intro x <;>
    simp [firstN,old,seed,start,level,pair,zero,spin,one,val_eq] <;>
    split_ifs <;> simp_all [spot]

def base : ℕ → ℤ
  | 0 => 1
  | n+1 => denominator (base n)
def coeff (s : Bool) (k : ℤ) : ℕ → Coeff × Coeff
  | 0 => (firstN,seed s)
  | n+1 => let y := coeff s k n
           (liftC (base n) y.2,next (base n) k y.1 y.2)

theorem certificate (s : Bool) (k : ℤ) (n : ℕ) :
    Rep (base n) (coeff s k n).1 (bands k old (start s) n) ∧
    Rep (base n) (coeff s k n).2 (bands k old (start s) (n+1)) := by
  induction n with
  | zero => exact init s
  | succ n ih => exact advance ih.1 ih.2 k

end Dent.Rows
