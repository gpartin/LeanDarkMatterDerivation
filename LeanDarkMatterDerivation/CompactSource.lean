/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CompactMeter

noncomputable section
namespace Dent.Compact
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

/-- Thin finite source on x = 0. The two probe samples lie outside it. -/
def spot (x : ℤ) : ℂ := if x = 0 then 1 else 0
def pair (x : ℤ) : ℂ := if x = 1 ∨ x = 2 then 1 else 0
def prior : Line := ⟨fun _ => 0, fun x => -I * pair x, fun _ => 19⟩
def launch : Line := ⟨spot, pair, fun _ => 19⟩
def trial (k : ℕ) (e : Pattern) := freePatch k e prior launch

theorem law (k : ℕ) (e : Pattern) :
    Stage1.FreelyEvolves h (fun n => fields (trial k e n)) :=
  coupled_free (clip k (spread e prior)) (clip k (spread e launch))

theorem source (k : ℕ) (e : Pattern) (i : Site) :
    (trial k e 0).p i = 0 ∧
    (trial k e 1).p i = (if inside k i then spot (i 0)*e.f (i 1) else 0) ∧
    (trial k e 0).u i = -I * (trial k e 1).u i ∧
    (trial k e 1).u i = (if inside k i then pair (i 0) else 0) ∧
    (trial k e 0).c i = 19 ∧ (trial k e 1).c i = 19 := by
  by_cases a : inside k i <;>
    simp [trial,freePatch,history,clip,spread,prior,launch,modulate,flat,a]

theorem separation (k : ℕ) (e : Pattern) (i : Site) :
    (trial k e 1).p i * (trial k e 1).u i = 0 := by
  obtain ⟨_,b,_,d,_⟩ := source k e i
  rw [b,d]
  unfold spot pair
  split_ifs <;> first | omega | simp

theorem first (k : ℕ) (e f : Pattern) :
    trial k e 0 = trial k f 0 := by
  simp [trial,freePatch,history,clip,spread,prior,modulate]

theorem equal_start (k : ℕ) (e f : Pattern) (i : Site) :
    record (trial k e 1) i = record (trial k f 1) i := by
  obtain ⟨_,b,_,d,_,g⟩ := source k e i
  obtain ⟨_,x,_,y,_,z⟩ := source k f i
  simp only [record,b,d,g,x,y,z]
  split
  · simp only [show ∀ a b : ℂ, wt (a*b) = wt a * wt b from
      fun a b => map_mul Complex.normSq a b, e.unit, f.unit]
  · rfl

theorem equal_energy (k : ℕ) (e f : Pattern) (i : Site) :
    nativeEnergy (fields (trial k e 0)) (fields (trial k e 1)) i =
    nativeEnergy (fields (trial k f 0)) (fields (trial k f 1)) i := by
  have g := equal_start k e f i
  simp only [record,Prod.mk.injEq] at g
  have a (x y z w : ℂ) : density (difference (xy x y) (xy z w)) = wt (z-x)+wt (w-y) := by
    simp [density,difference,xy,wt,Fin.sum_univ_succ]
  rw [first k e f]
  unfold nativeEnergy
  simp only [fields,a,(source k f i).1,sub_zero,g.1,g.2.1,g.2.2]

theorem start_quiet (k : ℕ) (e : Pattern) (i : Site) (j : C19Neighbor) :
    charge (row (trial k e 0)) (row (trial k e 1)) i = 0 ∧
    outflux h (probe (trial k e 1)) i j = 0 := by
  have a := source k e i
  have b := source k e (nb i j)
  simp only [charge,row,a.1,star_zero,zero_mul,Complex.zero_im,outflux,area,probe,
    a.2.2.2.1,b.2.2.2.1,a.2.2.2.2.2,b.2.2.2.2.2]
  unfold pair
  split_ifs <;> norm_num [Complex.mul_im]


end Dent.Compact
