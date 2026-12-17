/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReturnMasks

noncomputable section
namespace Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open G

def grow := 19^10 * d^10
def mixed (b : G) (i : Site) := diff (nearA b) i
def spring (b : G) (i : Site) := diff (nearC b) i
def probeCut (b : G) (i : Site) := diff (nearU b) i

def signalU (b : G) (i : Site) :=
  probeNum e (scale grow (maskU i)) zero (nearU b i) (nearC b i) (mixed b i)
def signalC (b : G) (i : Site) :=
  chiNum e (scale grow (maskC i)) zero (nearU b i) (nearC b i) zero (mixed b i) (spring b i)

theorem lift2 (g : G) (z : ℂ) (w : g.val = d*z) :
    (scale grow g).val = e*z := by
  rw [scalar,w]; unfold grow e denominator;push_cast;ring

theorem mixed_eq (b : G) (hb : wt b.val = 1) (i : Site) :
    (mixed b i).val = (e:ℂ)^2 * lap (area (probe (runRing 1 b.val 3))) i := by
  rw [← Int.cast_pow]
  exact diff_enc (area_enc (c3_ok b hb) (u3_ok b hb)) i

theorem empty_source (b : G) (z : ℤ) : zero.val = e * (runRing 1 b.val 3).p (axis z) := by
  rw [axial,mul_zero]; rfl

attribute [local irreducible] nearU nearC mixed probeNum chiNum diff e d

theorem u4_ok (b : G) (hb : wt b.val = 1) (z : ℤ) :
    (signalU b (axis z)).val = f * (runRing 1 b.val 4).u (axis z) := by
  exact probe_ok e _ _ _ _ _ (second 1 b.val) (runRing 1 b.val 3) (axis z)
    (lift2 _ _ (u_ok b hb _)) (empty_source b z) (u3_ok b hb _) (c3_ok b hb _)
    (mixed_eq b hb _)

set_option maxHeartbeats 1000000 in
theorem nodeC (d : ℤ) (old u c au lc : G) (s t : Duo) (i : Site)
    (o : old.val = d*s.c i) (a : t.p i = 0) (b : u.val = d*t.u i)
    (r : c.val = d*t.c i) (j : au.val = (d:ℂ)^2*lap (area (probe t)) i)
    (l : lc.val = d*lap t.c i) :
    (chiNum d old zero u c zero au lc).val = denominator d * (tick s t).c i := by
  unfold chiNum
  simp only [minus,plus,scalar,times,barred,linear,localTerm,areaTerm,denominator,
    tick,reaction,Dent.ac,h,show zero.val = 0 by rfl,show zero.mag = 0 by rfl]
  push_cast
  rw [size_enc _ _ _ b,size_enc _ _ _ r,o,r,b,j,l]
  simp only [star_mul,star_intCast,probe,row,a,star_zero,show wt 0 = 0 by simp [wt]]
  push_cast
  ring

theorem c4_ok (b : G) (hb : wt b.val = 1) (z : ℤ) :
    (signalC b (axis z)).val = f * (runRing 1 b.val 4).c (axis z) := by
  exact nodeC e _ _ _ _ _ (second 1 b.val) (runRing 1 b.val 3) (axis z)
    (lift2 _ _ (c_ok b hb _)) (axial 1 b.val 3 z) (u3_ok b hb _) (c3_ok b hb _)
    (mixed_eq b hb _) (diff_enc (c3_ok b hb) _)

end Dent.Ring.Return
