/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingExterior

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


/-- Reflection across the xz plane interchanges the two senses of winding. -/
def mirror (i : Site) : Site := ![i 0,-i 1,i 2]
def reflectBond : C19Neighbor → C19Neighbor :=
  ![0,1,3,2,4,5,7,6,9,8,10,11,12,13,16,17,14,15]
theorem involM : ∀ j, reflectBond (reflectBond j) = j := by decide
def refPerm : Equiv.Perm C19Neighbor := ⟨reflectBond,reflectBond,involM,involM⟩
theorem weightM (j) : c19Weight (refPerm j) = c19Weight j := by
  have h : ∀ j, (reflectBond j).val < 6 ↔ j.val < 6 := by decide
  unfold c19Weight
  change (if (reflectBond j).val < 6 then _ else _) = _
  simp only [h]

theorem moveM (i : Site) (j) : nb (mirror i) (refPerm j) = mirror (nb i j) := by
  have h : ∀ j, c19Coord 0 (reflectBond j) = c19Coord 0 j ∧
    c19Coord 1 (reflectBond j) = -c19Coord 1 j ∧ c19Coord 2 (reflectBond j) = c19Coord 2 j := by decide
  change nb (mirror i) (reflectBond j) = _
  funext a
  fin_cases a <;> simp [mirror,nb,infiniteGeometry,(h j).1,(h j).2.1,(h j).2.2]
  ring

theorem lapM (f : Field) (i : Site) : lap (f ∘ mirror) i = lap f (mirror i) := by
  rw [mean_lap,mean_lap,← Equiv.sum_comp refPerm (fun j =>
    (c19Weight j:ℂ)*f (nb (mirror i) j))]
  simp only [moveM,weightM,Function.comp_apply]

def reflectD (s : Duo) : Duo := ⟨s.p ∘ mirror,s.u ∘ mirror,s.c ∘ mirror⟩

theorem tickM (x y : Duo) : tick (reflectD x) (reflectD y) = reflectD (tick x y) := by
  have r : area (row (reflectD y)) = area (row y) ∘ mirror := rfl
  have s : area (probe (reflectD y)) = area (probe y) ∘ mirror := rfl
  simp only [tick,left,right,reaction,ap,ac,r,s,lapM]
  simp only [probe,row,reflectD,lapM]
  rfl

theorem reflectSite (j i : Site) : atSite j (mirror i) = atSite (mirror j) i := by
  have inv (v) : mirror (mirror v) = v := by funext a;fin_cases a <;> simp [mirror]
  have e : mirror i = j ↔ i = mirror j := by
    constructor <;> intro h
    · rw [← h,inv]
    · rw [h,inv]
  simp only [atSite,e]

theorem reversed (a b : ℂ) (n : ℕ) : runRing a (-b) n = reflectD (runRing a b n) := by
  have u : sensor ∘ mirror = sensor := by
    funext i
    simp only [Function.comp_apply,sensor,reflectSite,show mirror near = near by simp [near,axis,mirror],
      show mirror far = far by simp [far,axis,mirror]]
  have p : carrier a b ∘ mirror = carrier a (-b) := by
    funext i
    simp only [Function.comp_apply,carrier,reflectSite,show mirror east = east by simp [east,mirror],
      show mirror west = west by simp [west,mirror],show mirror north = south by simp [north,south,mirror],
      show mirror south = north by simp [north,south,mirror]]
    ring
  induction n using Nat.twoStepInduction with
  | zero =>
    have e : (fun i => -I*sensor i) ∘ mirror = (fun i => -I*sensor i) := by
      funext i; exact congrArg (fun z => -I*z) (congrFun u i)
    simp only [runRing,history,reflectD,first,e];rfl
  | one => simp only [runRing,history,reflectD,startRing,p,u];rfl
  | more n l m =>
    change tick (runRing a (-b) n) (runRing a (-b) (n+1)) = _
    rw [l,m,tickM];rfl

theorem direction_blind (a b : ℂ) (n : ℕ) : axialFlow a (-b) n = axialFlow a b n := by
  have z : nb near 4 = far := by funext j; fin_cases j <;> rfl
  simp only [axialFlow,outflux,z,reversed a b n,area,probe,reflectD,Function.comp_apply,
    show mirror near = near by simp [near,axis,mirror],show mirror far = far by simp [far,axis,mirror]]

end Dent.Ring
