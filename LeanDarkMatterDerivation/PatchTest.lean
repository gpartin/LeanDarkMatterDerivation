/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.PatchRates

noncomputable section
namespace Dent.Inference.Region
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter V37WeakSourceBalance
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology


def reading (q s : ℝ) (i : Dent.Site) :=
  1-localClock (live q s) 1 i / localClock (live q s) 0 i

theorem reported (q s : ℝ) (hs : 0 ≤ s) : reading q s = collectiveRead ball q s := by
  funext i
  have u : (live q s 1).p i ≠ 0 := by
    let t := if i ∈ ball then s else 0
    have m := material q t (by unfold t;split <;>simp [hs]) O
    change P * boost q (mark O t) ≠ 0 at m
    rw [show mark O t = t by simp [mark]] at m
    exact m
  have v : (live q s 2).p i ≠ 0 := by
    rw [psi2]
    intro e
    have w := wpP
    rw [e] at w
    exact background_interior.1.ne (by simpa [wt] using w)
  have c : localClock (live q s) 0 i = χref/19 := by
    have a : live q s 2 = advance (live q s 0) (live q s 1) := by
      unfold live whole; simp only [stream]
    unfold localClock
    rw [a,scalar_read _ _ _ u,← clock_sq]
    have t := baseline q s i
    rw [← clock_sq] at t
    exact t
  have d : localClock (live q s) 1 i = V37CycleClockLoad.clock (state (live q s 2)) i :=
    by unfold localClock;rw [step3,scalar_read _ _ _ v]
  rw [reading,c,d];rfl

theorem ten (q s : ℝ) (hs : 0 ≤ s) :
    enclosed ball (reading q s) = 10*decode (observed q s) O := by
  rw [reported q s hs,uniform_flux,central,read,show mark O s = s by simp [mark]]
  ring

def gain (q s : ℝ) := grand q s-grand q 0

theorem compare (s x y z : ℝ) (_hs : 0 < s)
    (hx : 49560*s < x ∧ x < 49561*s)
    (hy : 45302*s < y ∧ y < 45303*s)
    (hz : 577732*s < z ∧ z < 577733*s) :
    0 < y ∧ 109/100*y < x ∧ x < 110/100*y ∧ x < z := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

attribute [local irreducible] grand reading enclosed ball decode observed

/-- Separate 19-site preparation. Compare all energy allocated to the very same sites. -/
theorem patch_excess :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧
      reading 5 s = reading (-5) s ∧
      0 < gain 5 s ∧
      109/100 * gain 5 s < enclosed ball (reading 5 s) ∧
      enclosed ball (reading 5 s) < 110/100 * gain 5 s ∧
      enclosed ball (reading 5 s) < gain (-5) s ∧
      enclosed (extended ball) (reading 5 s) = 0 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := margins
  filter_upwards [self_mem_nhdsWithin,bounds ((dDecode 5).const_mul 10) a b,
    bounds (dTotal 5) c d,bounds (dTotal (-5)) e f,many_sites] with s hs x y z m
  change 0 < s at hs
  have eq : reading 5 s = reading (-5) s := by
    rw [reported _ _ hs.le,reported _ _ hs.le]
    funext i
    rw [uniform_patch,uniform_patch,same_clocks]
  simp only [quiet,mul_zero,sub_zero] at x
  have k := compare s _ _ _ hs x y z
  rw [← ten 5 s hs.le] at k
  refine ⟨hs,eq,k.1,k.2.1,k.2.2.1,k.2.2.2,?_⟩
  rw [reported _ _ hs.le];exact m.2.2.2

/-- No fixed spatial weighting can reveal inward displacement of aligned phase charge. -/
theorem frozen_moment (x y : Slice) (A : Patch) (g : Dent.Site → ℝ) (n : ℕ) :
    ∑ i ∈ A, g i * charge (stream x y n) (stream x y (n+1)) i =
    ∑ i ∈ A, g i * charge x y i := by
  apply Finset.sum_congr rfl
  intro i _
  have k := no_flow x y {i} n
  rw [Finset.sum_singleton,Finset.sum_singleton] at k
  rw [k]


end Dent.Inference.Region
