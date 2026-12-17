/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.PlaneData

noncomputable section
namespace Dent.Ring.Plane
open Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


theorem thirdU (b : G) : U₃ b = nearU b := by
  simp only [U₃,B₂,P,U₂,C₂,share_id];rfl

theorem thirdC (b : G) : C₃ b = nearC b := by
  simp only [C₃,B₂,A₂,P,U₂,C₂,share_id];rfl

def swap (s : Duo) : Duo := ⟨s.u,s.p,s.c⟩

attribute [local irreducible] probeNum chiNum diff

theorem p3 (b : G) (hb : wt b.val = 1) : enc e (P₃ b) (runRing 1 b.val 3).p := by
  intro i
  simp only [P₃,A₂,P,U₂,C₂,share_id]
  refine probe_ok d _ _ _ _ _ (swap (startRing 1 b.val)) (swap (second 1 b.val)) i ?_
    (u_ok b hb i) (p_ok b hb i) (c_ok b hb i) (ap_ok b hb i)
  simp only [scalar,plus,one_val,swap,startRing,(masks i 1 b.val).1]
  ring

theorem c3 (b : G) (hb : wt b.val = 1) : enc e (C₃ b) (runRing 1 b.val 3).c := by
  rw [thirdC]; exact c3_ok b hb

theorem u3 (b : G) (hb : wt b.val = 1) : enc e (U₃ b) (runRing 1 b.val 3).u := by
  rw [thirdU]; exact u3_ok b hb

theorem b3 (b : G) (hb : wt b.val = 1) :
    enc (e^2) (B₃ b) (area (probe (runRing 1 b.val 3))) := by
  rw [B₃,share_id]; exact area_enc (c3 b hb) (u3 b hb)

theorem a3 (b : G) (hb : wt b.val = 1) :
    enc (e^2) (A₃ b) (area (row (runRing 1 b.val 3))) := by
  rw [A₃,share_id]; exact area_enc (c3 b hb) (p3 b hb)

theorem grad {g : Site → G} {w : Field} (p : enc (e^2) g w) (i) :
    (diff g i).val = (e:ℂ)^2 * lap w i := by rw [diff_enc p,Int.cast_pow]

attribute [local irreducible] e d P₃ C₃ U₃ B₃ A₃

theorem u4 (b : G) (hb : wt b.val = 1) : enc f (U₄ b) (runRing 1 b.val 4).u := by
  intro i
  rw [U₄,U₂,share_id]
  exact probe_ok e _ _ _ _ _ (second 1 b.val) (runRing 1 b.val 3) i
    (lift2 _ _ (u_ok b hb _)) (p3 b hb _) (u3 b hb _) (c3 b hb _) (grad (b3 b hb) _)

theorem c4 (b : G) (hb : wt b.val = 1) : enc f (C₄ b) (runRing 1 b.val 4).c := by
  intro i
  rw [C₄,C₂,share_id]
  exact chi_ok e _ _ _ _ _ _ _ (second 1 b.val) (runRing 1 b.val 3) i
    (lift2 _ _ (c_ok b hb _)) (p3 b hb _) (u3 b hb _) (c3 b hb _)
    (grad (b3 b hb) _) (grad (a3 b hb) _) (diff_enc (c3 b hb) _)

theorem b4 (b : G) (hb : wt b.val = 1) :
    enc (f^2) (B₄ b) (area (probe (runRing 1 b.val 4))) := by
  rw [B₄,share_id]; exact area_enc (c4 b hb) (u4 b hb)

end Dent.Ring.Plane
