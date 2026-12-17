/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingLoop

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Dent.Compact (EqualAt tick_eq enclosure mem_box)
open Dent.Late (inside inc outer)
open Dent.Inference.Region (enclosed flat_cut)

theorem support (a b : ℂ) (n : ℕ) :
    ∀ {i}, ¬ inside (2+n) i → EqualAt (runRing a b n) (runRing 0 0 n) i := by
  induction n using Nat.twoStepInduction with
  | zero => intro i _;exact ⟨rfl,rfl,rfl⟩
  | one =>
    intro i g
    have z : ¬ onRing i := by
      intro w;apply g
      rcases w with w|w|w|w <;> rw [w] <;> decide
    exact ⟨(absent a b i z).trans (absent 0 0 i z).symm,rfl,rfl⟩
  | more n l r =>
    intro i g
    refine tick_eq (l (i := i) (fun h => g (inc h (by omega))))
      (r (i := i) (fun h => g (inc h (by omega)))) ?_
    intro j
    apply r
    intro e
    have z := outer e (c19Reverse j)
    unfold nb at z
    rw [infiniteGeometry.neighbor_reverse] at z
    exact g (inc z (by omega))

def deltaClock (a b : ℂ) (n : ℕ) (i : Site) :=
  observedSheet (runRing a b n) i - observedSheet (runRing 0 0 n) i

theorem cancellation (a b : ℂ) (n : ℕ) :
    enclosed (enclosure (2+n+1)) (deltaClock a b n) = 0 := by
  have z (i) (v : ¬ inside (2+n) i) : deltaClock a b n i = 0 := by
    have t := (support a b n v).2.2
    simp only [deltaClock,observedSheet,clock,V37CycleClockLoad.clock,V37CycleClockLoad.y,fields,t,
      sub_self]
  apply flat_cut
  intro i _ j hj
  have h : ¬ inside (2+n+1) (nb i j) := fun d => hj ((mem_box _ _).mpr d)
  rw [z i (fun w => h (outer w j)),z _ (fun w => h (inc w (by omega)))]

theorem off_axis :
    wt ((second 1 (-I)).p corner) = 32/361^2 ∧
    wt ((second 1 1).p corner) = 64/361^2 ∧
    wt ((second 1 (-1)).p corner) = 0 := by
  norm_num [interference,wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]

end Dent.Ring
