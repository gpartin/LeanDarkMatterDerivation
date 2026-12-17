/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Kernel

noncomputable section
namespace Dent.Point
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

def u (n : ℕ) (i : Site) := ((jet n 0).p i).re
def v (n : ℕ) (i : Site) := ((jet n 0).p i).im
def D (n : ℕ) (i : Site) := -38*((jet n 0).c i).re

theorem transfer (f : Field) (i : Site) (m : ℂ →ₗ[ℝ] ℝ) :
    T (fun j => m (f j)) i = m (f i) - 2/361*m (lap f i) := by
  rw [mean_lap,map_sub,map_sum]
  have e (w : ℝ) (z : ℂ) : m ((w:ℂ)*z) = w*m z := by
    rw [← Complex.real_smul,map_smul,smul_eq_mul]
  have c : m (24*f i) = 24*m (f i) := by simpa using e 24 (f i)
  simp only [e,c,T,N,a]; ring

theorem uv (n i) :
    u (n+2) i = T (u (n+1)) i - u n i ∧ v (n+2) i = T (v (n+1)) i - v n i := by
  have p : jet (n+2) 0 = advance 0 (jet n 0) (jet (n+1) 0) := by rw [jet,solution]; rfl
  have r := transfer (jet (n+1) 0).p i Complex.reLm
  have s := transfer (jet (n+1) 0).p i Complex.imLm
  obtain ⟨b,c,_⟩ := Spatial.scalar_step (jet n 0) (jet (n+1) 0) i
  unfold u v
  change T (fun j => ((jet (n+1) 0).p j).re) i = ((jet (n+1) 0).p i).re - 2/361*(lap (jet (n+1) 0).p i).re at r
  change T (fun j => ((jet (n+1) 0).p j).im) i = ((jet (n+1) 0).p i).im - 2/361*(lap (jet (n+1) 0).p i).im at s
  rw [p,r,s]
  constructor
  · linear_combination b / 361
  · linear_combination c / 361

theorem dep (n i) :
    D (n+2) i = D (n+1) i + T (D (n+1)) i - D n i +
      2*(u (n+1) i*(2*u (n+1) i-u n i-u (n+2) i) +
         v (n+1) i*(2*v (n+1) i-v n i-v (n+2) i)) := by
  have p : jet (n+2) 0 = advance 0 (jet n 0) (jet (n+1) 0) := by rw [jet,solution]; rfl
  have e : T (D (n+1)) i = D (n+1) i - 2/361*(-38*(lap (jet (n+1) 0).c i).re) := by
    exact transfer (jet (n+1) 0).c i ((-38:ℝ) • Complex.reLm)
  rw [e]; unfold D u v; rw [p]
  linear_combination -38*(Spatial.scalar_step (jet n 0) (jet (n+1) 0) i).2.2

theorem initial (i) : u 0 i = a*X i ∧ v 0 i = -X i ∧ u 1 i = X i ∧
    v 1 i = 0 ∧ D 0 i = 0 ∧ D 1 i = 0 := by
  by_cases e : i = O <;> simp [u,v,D,jet,solution,seed,X,e]

theorem second (i) : u 2 i = Y i ∧ v 2 i = X i ∧ D 2 i = 818/361*X i := by
  have h := uv 0 i
  have eu : u 1 = X := funext fun j => (initial j).2.2.1
  have ev : v 1 = fun _ => 0 := funext fun j => (initial j).2.2.2.1
  obtain ⟨b,c,_,_,d,f⟩ := initial i
  rw [eu,ev,b,c] at h
  have r : u 2 i = Y i := by rw [h.1,T,Y]; ring
  have s : v 2 i = X i := by simp [h.2,T,N]
  refine ⟨r,s,?_⟩
  have ed : D 1 = fun _ => 0 := funext fun j => (initial j).2.2.2.2.2
  rw [dep 0,ed,d,eu,ev,b,r]
  have z : T (fun _ => 0) i = 0 := by simp [T,N]
  rw [z]
  by_cases e : i = O <;> simp [X,e,y_origin,a]
  ring

theorem third (i) : u 3 i = Z i-X i ∧ v 3 i = A i := by
  obtain ⟨r,s⟩ := uv 1 i
  rw [show u 2 = Y from funext fun j => (second j).1,(initial i).2.2.1] at r
  rw [show v 2 = X from funext fun j => (second j).2.1,(initial i).2.2.2.1,sub_zero] at s
  exact ⟨r,s⟩

theorem fourth (i) : u 4 i = E i-A i-Y i ∧ v 4 i = Z i+a*A i-X i := by
  obtain ⟨r,s⟩ := uv 2 i
  rw [show u 3 = fun j => Z j-X j from funext fun j => (third j).1,(second i).1] at r
  rw [show v 3 = A from funext fun j => (third j).2,(second i).2.1] at s
  constructor
  · rw [r]; simp only [E,A,T,N,mul_sub,Finset.sum_sub_distrib]; ring
  · have ab : A = fun j => a*X j + Y j := rfl
    rw [s,ab]
    simp only [Z,T,N,mul_add,Finset.sum_add_distrib]
    have m : ∑ d, c19Weight d*(a*X (nb i d)) = a * ∑ d, c19Weight d*X (nb i d) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [m]; unfold Y N; ring

end Dent.Point
