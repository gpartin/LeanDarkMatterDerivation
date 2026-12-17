/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReturnAlgebra

noncomputable section
namespace Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open G

def denominator (d : ℤ) := 19^10 * d^11
def linear (d : ℤ) := 19^10 * d^10
def localTerm (d : ℤ) := 19^8 * d^8
def areaTerm (d : ℤ) := 2 * 19^6 * d^8

/-- Closed numerator of the live probe response, including source density. -/
def probeNum (d : ℤ) (old p u c au : G) : G :=
  ((scale (linear d) ((scale 2 u).sub old)).sub
    (scale (localTerm d * (c.mag+u.mag+p.mag)) u)).sub
    (scale (areaTerm d) (c.bar.mul au))

/-- The χ numerator includes the sixth-power well, both area reactions and
the full vector spring. No direction is projected away. -/
def chiNum (d : ℤ) (old p u c ap au lc : G) : G :=
  (((scale (linear d) ((scale 2 c).sub old)).sub
    (scale (localTerm d * (p.mag+u.mag)+3*(c.mag-361*d^2)^5) c)).sub
    (scale (areaTerm d) ((p.bar.mul ap).add (u.bar.mul au)))).sub
    (scale (2 * 19^8 * d^10) lc)

theorem size_enc (d : ℤ) (g : G) (z : ℂ) (e : g.val = d*z) :
    (g.mag : ℂ) = (d:ℂ)^2 * (wt z:ℂ) := by
  rw [size,e,star_mul,star_intCast,← Sheets.sq]
  ring

theorem probe_ok (d : ℤ) (old p u c au : G) (s t : Duo) (i : Site)
    (o : old.val = d*s.u i) (a : p.val = d*t.p i) (b : u.val = d*t.u i)
    (r : c.val = d*t.c i) (j : au.val = (d:ℂ)^2*lap (area (probe t)) i) :
    (probeNum d old p u c au).val = denominator d * (tick s t).u i := by
  simp only [probeNum,minus,scalar,times,barred,linear,localTerm,areaTerm,denominator,
    tick,right,Dent.ap,h]
  push_cast
  rw [size_enc _ _ _ a,size_enc _ _ _ b,size_enc _ _ _ r,o,r,b,j,star_mul,star_intCast]
  simp only [probe]
  ring

set_option maxHeartbeats 1000000 in
theorem chi_ok (d : ℤ) (old p u c ap au lc : G) (s t : Duo) (i : Site)
    (o : old.val = d*s.c i) (a : p.val = d*t.p i) (b : u.val = d*t.u i)
    (r : c.val = d*t.c i) (j : au.val = (d:ℂ)^2*lap (area (probe t)) i)
    (k : ap.val = (d:ℂ)^2*lap (area (row t)) i) (l : lc.val = d*lap t.c i) :
    (chiNum d old p u c ap au lc).val = denominator d * (tick s t).c i := by
  simp only [chiNum,minus,plus,scalar,times,barred,linear,localTerm,areaTerm,denominator,
    tick,reaction,Dent.ac,h]
  push_cast
  rw [size_enc _ _ _ a,size_enc _ _ _ b,size_enc _ _ _ r,o,r,b,a,j,k,l]
  simp only [star_mul,star_intCast,probe,row]
  ring

end Dent.Ring.Return
