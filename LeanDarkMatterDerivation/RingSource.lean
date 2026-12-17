/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingAxis

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open LeanEinstein.Stage2 (nativeEnergy)
def east : Site := ![1,0,0]
def west : Site := ![-1,0,0]
def north : Site := ![0,1,0]
def south : Site := ![0,-1,0]
def near := axis 1
def far := axis 2

def atSite (j i : Site) : ℂ := if i = j then 1 else 0

def carrier (a b : ℂ) (i : Site) :=
  a * (atSite east i - atSite west i) + b * (atSite north i - atSite south i)
def sensor (i : Site) := atSite near i + atSite far i
def first : Duo := ⟨fun _ => 0,fun i => -I*sensor i,fun _ => 19⟩
def startRing (a b : ℂ) : Duo := ⟨carrier a b,sensor,fun _ => 19⟩
def runRing (a b : ℂ) := history first (startRing a b)
theorem free (a b) : Stage1.FreelyEvolves h (fun n => fields (runRing a b n)) :=
  coupled_free first (startRing a b)

theorem turn_twice (i : Site) : turn (turn i) = i := by
  funext j; fin_cases j <;> simp [turn]
theorem at_turn (j i : Site) : atSite j (turn i) = atSite (turn j) i := by
  have e : turn i = j ↔ i = turn j := by
    constructor <;> intro h
    · rw [← h,turn_twice]
    · rw [h,turn_twice]
  simp only [atSite,e]

theorem axial (a b : ℂ) (n : ℕ) (z : ℤ) : (runRing a b n).p (axis z) = 0 := by
  have g (i) : sensor (turn i) = sensor i := by
    simp only [sensor,at_turn,show turn near = near by simp [turn,near,axis],
      show turn far = far by simp [turn,far,axis]]
  refine dark_axis (s := first) (t := startRing a b) ?_ ?_ n z
  · intro i; simp [first,g]
  · intro i
    simp only [startRing,g,carrier,at_turn,show turn east = west by simp [east,west,turn],
      show turn west = east by simp [east,west,turn],show turn north = south by simp [north,south,turn],
      show turn south = north by simp [north,south,turn],and_self,and_true]
    ring

def onRing (i : Site) := i = east ∨ i = west ∨ i = north ∨ i = south

theorem values (a b : ℂ) :
    carrier a b east = a ∧ carrier a b north = b ∧
    carrier a b west = -a ∧ carrier a b south = -b := by
  have e : east ≠ west := by decide
  have f : east ≠ north := by decide
  have g : east ≠ south := by decide
  have l : west ≠ north := by decide
  have m : west ≠ south := by decide
  have r : north ≠ south := by decide
  simp [carrier,atSite,e,f,g,l,m,r,e.symm,f.symm,g.symm,l.symm,m.symm,r.symm]

theorem absent (a b : ℂ) (i : Site) (hi : ¬ onRing i) : carrier a b i = 0 := by
  simp only [onRing,not_or] at hi
  simp [carrier,atSite,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]

theorem matched (a b c d : ℂ) (u : wt a = wt c) (v : wt b = wt d) (i : Site) :
    wt (carrier a b i) = wt (carrier c d i) := by
  obtain ⟨e,n,w,s⟩ := values a b
  obtain ⟨g,l,q,r⟩ := values c d
  by_cases j : onRing i
  · have m (x : ℂ) : wt (-x) = wt x := Complex.normSq_neg x
    rcases j with j|j|j|j
    · rw [j,e,g,u]
    · rw [j,w,q,m,m,u]
    · rw [j,n,l,v]
    · rw [j,s,r,m,m,v]
  · rw [absent _ _ _ j,absent _ _ _ j]

def energy (a b : ℂ) := nativeEnergy (fields first) (fields (startRing a b))
theorem increment (a b : ℂ) (i : Site) :
    energy a b i - energy 0 0 i = 361/2 * wt (carrier a b i) := by
  have k (x y z w : ℂ) : density (difference (xy x y) (xy z w)) = wt (z-x)+wt (w-y) := by
    simp [density,difference,xy,wt,Fin.sum_univ_succ]
  have u : carrier 0 0 i = 0 := by simp [carrier]
  simp only [energy,nativeEnergy,fields,k,first,startRing,u,sub_zero,show wt 0 = 0 by simp [wt]]
  ring

theorem matched_energy (a b c d : ℂ) (u : wt a = wt c) (v : wt b = wt d) (i : Site) :
    energy a b i = energy c d i := by
  have t := increment a b i
  rw [matched a b c d u v i,← increment] at t
  exact sub_left_inj.mp t

end Dent.Ring
