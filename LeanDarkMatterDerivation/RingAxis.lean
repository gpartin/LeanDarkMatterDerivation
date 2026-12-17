/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CompactDelay

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


def turn (i : Site) : Site := ![-i 0,-i 1,i 2]
def flipBond : C19Neighbor → C19Neighbor :=
  ![1,0,3,2,4,5,9,8,7,6,12,13,10,11,16,17,14,15]
theorem invol : ∀ j, flipBond (flipBond j) = j := by decide
def perm : Equiv.Perm C19Neighbor := ⟨flipBond,flipBond,invol,invol⟩
theorem weight (j) : c19Weight (perm j) = c19Weight j := by
  have h : ∀ j, (flipBond j).val < 6 ↔ j.val < 6 := by decide
  unfold c19Weight
  change (if (flipBond j).val < 6 then _ else _) = _
  simp only [h]

theorem move (i : Site) (j) : nb (turn i) (perm j) = turn (nb i j) := by
  have h : ∀ j, c19Coord 0 (flipBond j) = -c19Coord 0 j ∧
    c19Coord 1 (flipBond j) = -c19Coord 1 j ∧ c19Coord 2 (flipBond j) = c19Coord 2 j := by decide
  change nb (turn i) (flipBond j) = _
  funext a
  fin_cases a <;> simp [turn,nb,infiniteGeometry,(h j).1,(h j).2.1,(h j).2.2] <;> ring

theorem parity (f : Field) (z : ℂ) (g : ∀ i, f (turn i) = z*f i) (i : Site) :
    lap f (turn i) = z * lap f i := by
  rw [mean_lap,mean_lap,← Equiv.sum_comp perm (fun j =>
    (c19Weight j:ℂ)*f (nb (turn i) j))]
  simp only [move,weight,g,mul_sub,Finset.mul_sum,mul_left_comm z]

def balanced (s : Duo) := ∀ i, s.p (turn i) = -s.p i ∧
    s.u (turn i) = s.u i ∧ s.c (turn i) = s.c i

theorem preserve {s t : Duo} (a : balanced s) (b : balanced t) :
    balanced (tick s t) := by
  intro i
  have p := parity (area (row t)) (-1) (fun j => by
    simp [area,row,(b j).1,(b j).2.2]) i
  have u := parity (area (probe t)) 1 (fun j => by
    simp [area,probe,(b j).2.1,(b j).2.2]) i
  have c := parity t.c 1 (fun j => by simp [(b j).2.2]) i
  simp only [tick,left,right,reaction,ap,ac,p,u]
  simp only [probe,row,c,(a i).1,(a i).2.1,(a i).2.2,(b i).1,(b i).2.1,
    (b i).2.2,wt,Complex.normSq_neg,star_neg]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem conserved {s t : Duo} (a : balanced s) (b : balanced t) (n : ℕ) :
    balanced (history s t n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact a
  | one => exact b
  | more _ x y => exact preserve x y

def axis (z : ℤ) : Site := ![0,0,z]
theorem dark_axis {s t : Duo} (a : balanced s) (b : balanced t) (n : ℕ) (z : ℤ) :
    (history s t n).p (axis z) = 0 := by
  have g := (conserved a b n (axis z)).1
  rw [show turn (axis z) = axis z by simp [turn,axis]] at g
  exact neg_eq_self.mp g.symm

end Dent.Ring
