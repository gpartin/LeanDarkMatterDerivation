/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingStencil

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


def loaded (i : Site) := i = near ∨ i = far
theorem distinct {i} (hi : onRing i) : ¬ loaded i := by
  rcases hi with e|e|e|e <;> rw [e] <;> unfold loaded <;> decide

theorem empty (i) (hi : ¬ loaded i) : sensor i = 0 ∧ S i = 0 := by
  simp only [loaded,not_or] at hi
  simp [sensor,S,atSite,delta,hi.1,hi.2]

theorem placed (i) (hi : loaded i) :
    sensor i = 1 ∧ S i = 1 ∧ stencil S i = 22 ∧
    stencil (stencil S) i = 532 ∧ ¬ onRing i := by
  have z : ¬ onRing i := fun e => distinct e hi
  have v : near ≠ far := by decide
  obtain ⟨_,_,⟨p,q,_,_⟩,_⟩ := spatial
  refine ⟨?_,?_,?_,?_,z⟩
  · rcases hi with h|h
    · simp [h,sensor,atSite,v]
    · simp [h,sensor,atSite,v.symm]
  · rcases hi with h|h <;> rw [h] <;> decide
  · rcases hi with h|h <;> rw [h]
    · exact p
    · exact q
  · rcases hi with h|h <;> rw [h]
    · exact twice.1
    · exact twice.2

theorem uncovered (i) (hi : ¬ onRing i) : M i = 0 := by
  simp only [onRing,not_or] at hi
  simp [M,delta,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]

theorem ring_data (a b : ℂ) (m : ℝ) (ha : wt a = m) (hb : wt b = m) (i) (hi : onRing i) :
    M i = 1 ∧ stencil S i = -1 ∧ wt (carrier a b i) = m ∧
    lap (carrier a b) i = 24 * carrier a b i := by
  obtain ⟨e,n,w,s⟩ := values a b
  obtain ⟨⟨ex,ey,wx,wy,nx,ny,sx,sy⟩,⟨ce,cw,cn,cs⟩,_⟩ := spatial
  have neg (u : ℂ) : wt (-u) = wt u := Complex.normSq_neg _
  rw [lap_carrier]
  rcases hi with g|g|g|g <;> rw [g] <;> refine ⟨by decide,?_,?_,?_⟩
  · exact ce
  · rw [e,ha]
  · norm_num [e,ex,ey];ring
  · exact cw
  · rw [w,neg,ha]
  · norm_num [w,wx,wy];ring
  · exact cn
  · rw [n,hb]
  · norm_num [n,nx,ny];ring
  · exact cs
  · rw [s,neg,hb]
  · norm_num [s,sx,sy];ring

def gap : ℂ := 405/6859
def dent (m : ℝ) : ℂ := (409/6859)*m
def alpha : ℂ := 360/361 + I
def beta : ℂ := 316/361 + I
def U (i : Site) := alpha*sensor i - 2/361*(stencil S i:ℂ)
def C (m : ℝ) (i : Site) := 19 - gap*sensor i - dent m*(M i:ℂ)

end Dent.Ring
