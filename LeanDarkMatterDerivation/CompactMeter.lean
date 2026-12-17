/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CompactCone

noncomputable section
namespace Dent.Compact
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Dent.Late (inside inc outer)
open Dent.Inference.Region (enclosed flat_cut)

/-- The internal detector has access to the probe, χ and the carrier intensity.
It does not observe the phase pattern of the source. -/
def record (s : Duo) (i : Site) := (s.u i,s.c i,wt (s.p i))

theorem same (k : ℕ) (e f : Pattern) (a b : Line) (n : ℕ) {r : ℕ} {i : Site}
    (hr : r+n ≤ k) (hi : inside r i) :
    record (freePatch k e a b n) i = record (freePatch k f a b n) i := by
  obtain ⟨x,y,z⟩ := core k e a b n hr hi
  obtain ⟨p,q,w⟩ := core k f a b n hr hi
  simp only [record,x,y,z,p,q,w,spread,power_eq]

theorem bond_same {x y : Duo} {i : Site} (j : C19Neighbor)
    (a : record x i = record y i) (b : record x (nb i j) = record y (nb i j)) :
    outflux h (probe x) i j = outflux h (probe y) i j := by
  simp only [record,Prod.mk.injEq] at a b
  simp only [outflux,area,probe,a.1,b.1,a.2.1,b.2.1]

/-- All normal fluxes, including every edge bond crossing the interface. -/
def inward (s : Duo) (i : Site) : ℝ := -∑ j : C19Neighbor,
  if c19Coord 0 j = 1 then outflux h (probe s) i j else 0

theorem signal_eq (k : ℕ) (e f : Pattern) (a b : Line) (n : ℕ) {r : ℕ} {i : Site}
    (hr : r+1+n ≤ k) (hi : inside r i) :
    inward (freePatch k e a b n) i = inward (freePatch k f a b n) i := by
  unfold inward
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bond_same j (same k e f a b n (by omega) hi) (same k e f a b n hr (outer hi j))]

def enclosure (r : ℕ) : Finset Site :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(r:ℤ)) r)

theorem mem_box (r : ℕ) (i : Site) : i ∈ enclosure r ↔ inside r i := by
  simp only [enclosure,Fintype.mem_piFinset,Finset.mem_Icc,inside,abs_le]

/-- This uses V1's actual signed estimator, with all compensating sites. -/
theorem compensated (k : ℕ) (e : Pattern) (a b : Line) (n : ℕ) :
    enclosed (enclosure (k+n+1)) (observedSheet (freePatch k e a b n)) = 0 := by
  apply flat_cut
  intro i _ j hj
  have out : ¬ inside (k+n+1) (nb i j) := fun d => hj ((mem_box _ _).mpr d)
  have u := finite k e a b n (i := i) (fun w => out (outer w j))
  have v := finite k e a b n (i := nb i j) (fun w => out (inc w (by omega)))
  simp only [observedSheet,clock,V37CycleClockLoad.clock,V37CycleClockLoad.y,fields,u.2.2,v.2.2,quiet]

end Dent.Compact
