/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.StageThree

noncomputable section
namespace Dent.WakeTest.Budget
open Dent.Ring.Return
open Dent.Sheets hiding field
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G

open Dent.WakeTest.Memory
open Ring.Plane (share share_id)
open Inference.Region (ball enclosed gather)
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2


/-- Integer coordinates for a single two-component transverse slice. -/
structure Frame where
  p : Site → G
  u : Site → G
  c : Site → G

structure Represents (m : ℤ) (x : Frame) (v : Duo) : Prop where
  p : enc m x.p v.p
  u : enc m x.u v.u
  c : enc m x.c v.c

def two (s : Bool) : Frame := ⟨share (P s),share (U s),share (C s)⟩
def threeF (s : Bool) : Frame := ⟨pN s,uN3 s,cN3 s⟩
def four (s : Bool) : Frame :=
  ⟨share fun i => probeNum e (scale grow (P s i)) (uN3 s i) (pN s i) (cN3 s i) (diff (lastP s) i),
   share fun i => probeNum e (scale grow (U s i)) (pN s i) (uN3 s i) (cN3 s i) (diff (lastU s) i),
   lastC s true⟩

theorem encode2 (s) : Represents d (two s) (field s 2) := by
  rw [second,two,share_id,share_id,share_id]
  exact ⟨p2 s,u2 s,c2 s⟩

theorem enc3 (s) : Represents e (threeF s) (Z s) := by
  simp only [threeF,pN,uN3,cN3,oldArea,oldProbe,oldChi,share_id]
  exact ⟨p3 s,u3 s,c3 s⟩

theorem encode3 (s) : Represents e (threeF s) (field s 3) := by
  rw [third]; exact enc3 s

def mixedP (x : Frame) := share fun i => (x.c i).mul (x.p i)
def mixedU (x : Frame) := share fun i => (x.c i).mul (x.u i)

variable {m : ℤ} {x : Frame} {v : Duo}

theorem p_lap (a : Represents m x v) (i) :
    (diff (mixedP x) i).val = (m:ℂ)^2*lap (area (row v)) i := by
  rw [mixedP,share_id,← Int.cast_pow];exact diff_enc (area_enc a.c a.p) i

theorem u_lap (a : Represents m x v) (i) :
    (diff (mixedU x) i).val = (m:ℂ)^2*lap (area (probe v)) i := by
  rw [mixedU,share_id,← Int.cast_pow];exact diff_enc (area_enc a.c a.u) i

set_option maxHeartbeats 1000000
theorem encode4 (s) : Represents f (four s) (field s 4) := by
  rw [four,share_id,share_id]
  refine ⟨?_,?_,exact_full s⟩
  · rw [fourth]
    intro i
    exact probe_ok e _ _ _ _ _ (swap (Y s)) (swap (Z s)) i (lift2 _ _ (p2 s i))
      ((enc3 s).u i) ((enc3 s).p i) ((enc3 s).c i) (p_lap (enc3 s) i)
  · rw [fourth]
    intro i
    exact probe_ok e _ _ _ _ _ (Y s) (Z s) i (lift2 _ _ (u2 s i))
      ((enc3 s).p i) ((enc3 s).u i) ((enc3 s).c i) (u_lap (enc3 s) i)

/-- The forward kinetic term at 4 needs a fifth-layer polynomial.
Only the first 19 values are used. -/
def five (s : Bool) : Frame :=
  let x := four s
  let y := threeF s
  ⟨fun i => probeNum f (scale (linear e) (y.p i)) (x.u i) (x.p i) (x.c i) (diff (mixedP x) i),
   fun i => probeNum f (scale (linear e) (y.u i)) (x.p i) (x.u i) (x.c i) (diff (mixedU x) i),
   fun i => chiNum f (scale (linear e) (y.c i)) (x.p i) (x.u i) (x.c i)
      (diff (mixedP x) i) (diff (mixedU x) i) (diff x.c i)⟩

theorem rescale {k : ℤ} {a : G} {z : ℂ} (p : a.val = k*z) :
    (scale (linear k) a).val = denominator k*z := by
  rw [scalar,p,linear,denominator];push_cast;ring

attribute [local irreducible] four threeF mixedP mixedU diff chiNum probeNum e
theorem forward (s n) : field s (n+2) = tick (field s n) (field s (n+1)) := by
  unfold field runProbe; rw [Sheets.history]
theorem encode5 (s) : Represents (denominator f) (five s) (field s 5) := by
  rw [show field s 5 = tick (field s 3) (field s 4) from forward s 3]
  let a := field s 3
  let b := field s 4
  have h := encode3 s
  have k := encode4 s
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · exact probe_ok f _ _ _ _ _ (swap a) (swap b) i (rescale (h.p i)) (k.u i)
      (k.p i) (k.c i) (p_lap k i)
  · exact probe_ok f _ _ _ _ _ a b i (rescale (h.u i)) (k.p i)
      (k.u i) (k.c i) (u_lap k i)
  · exact chi_ok f _ _ _ _ _ _ _ a b i (rescale (h.c i)) (k.p i)
      (k.u i) (k.c i) (u_lap k i) (p_lap k i) (diff_enc k.c i)

end Dent.WakeTest.Budget
