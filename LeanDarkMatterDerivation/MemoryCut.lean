/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.MemoryBoundary

noncomputable section
namespace Dent.WakeTest.Memory
open Dent.Ring.Return Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G


open Ring.Plane (share share_id)
open Inference.Region (ball)

/-- Reuse equal arguments in the exact integer polynomial on the boundary. -/
def oldArea (s : Bool) := share (A s)
def oldProbe (s : Bool) := share (Barea s)
def oldChi (s : Bool) := share (C s)
def pN (s : Bool) := share fun i =>
  probeNum d (if s then scale d (waveN i) else zero) (U s i) (P s i) (C s i)
    (diff (oldArea s) i)
def uN3 (s : Bool) := share fun i =>
  probeNum d (beforeN i) (P s i) (U s i) (C s i) (diff (oldProbe s) i)
def cN3 (s : Bool) := share fun i =>
  chiNum d ⟨19*d,0⟩ (P s i) (U s i) (C s i) (diff (oldArea s) i)
    (diff (oldProbe s) i) (diff (oldChi s) i)
def lastP (s : Bool) := share fun i => (cN3 s i).mul (pN s i)
def lastU (s : Bool) := share fun i => (cN3 s i).mul (uN3 s i)
def lastC (s includeP : Bool) := share fun i =>
  chiNum e (scale grow (C s i)) (if includeP then pN s i else zero)
    (uN3 s i) (cN3 s i) (if includeP then diff (lastP s) i else zero)
    (diff (lastU s) i) (diff (cN3 s) i)

theorem masks (s keep : Bool) (i) :
    lastC s keep i =
      chiNum e (scale grow (C s i)) (if keep then P3 s i else zero)
        (U3 s i) (C3n s i) (if keep then diff (AP s) i else zero)
        (diff (AU s) i) (diff (C3n s) i) := by
  simp only [lastC,lastP,lastU,cN3,pN,uN3,oldArea,oldProbe,oldChi,share_id]
  rfl

def base (i : Site) := lastC false true i
def rem (i : Site) := lastC true false i
def full (i : Site) := lastC true true i
def prices (i : Site) (a b : ℤ) :=
  a*f < 10000*low (base i) (rem i) ∧ b*f < 10000*low (rem i) (full i)
instance (i : Site) (a b : ℤ) : Decidable (prices i a b) := by unfold prices;infer_instance

def limits (i : Site) := i ∈ ball ∨
  (10000*high (base i) (rem i) < 36*f ∧ 10000*high (rem i) (full i) < 3*f)
instance (i : Site) : Decidable (limits i) := by unfold limits;infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 15000000

theorem renewed_at_face : prices R 1350 500 := by decide +kernel
theorem inner_last : ∀ j : C19Neighbor, j ≠ 0 → prices (nb O j) (-4) (-4) := by decide +kernel
theorem outer_last : ∀ j k, limits (nb (nb O j) k) := by decide +kernel

end Dent.WakeTest.Memory
