/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Share
import LeanDarkMatterDerivation.Transport

noncomputable section
namespace Dent.Late
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter

/-- The contact patch is a 5 by 5 square at x = 0. Its two receiver patches
are at x = ±2. All readouts use one compact launch on the infinite lattice. -/
def window (s : ℕ → Slice) (M : ℝ) (i : Site) : Prop :=
  passes s i ∧ quiet s M 3 i ∧ quiet s M 4 i ∧
    fraction s 3 i (3/100) (4/100) ∧ fraction s 4 i (8/1000) (9/1000)

def departure (s : ℕ → Slice) (M : ℝ) : Prop :=
  Stage1.FreelyEvolves h (fun n => native (s n)) ∧
  (∀ i, (s 0).c i = 19 ∧ (s 1).c i = 19) ∧
  (∀ i, i ∉ box → (s 0).p i = 0 ∧ (s 1).p i = 0) ∧
  (∀ i, central i → window s M i) ∧
  (∀ i, inside 2 i → plane i = 2 → charge (s 1) (s 2) i < charge (s 4) (s 5) i)

theorem initial (t : ℝ) :
    (∀ i, (story t 0).c i = 19 ∧ (story t 1).c i = 19) ∧
    (∀ i, i ∉ box → (story t 0).p i = 0 ∧ (story t 1).p i = 0) := by
  constructor
  · intro i; simp [story,q,solution,init,encode,radius]
  · intro i hi; simp only [story,q,solution,encode,support hi,mul_zero,and_self]

theorem finite_patch {P : Site → ℝ → Prop}
    (hp : ∀ i, inside 2 i → ∀ᶠ t in 𝓝 (0:ℝ), P i t) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, inside 2 i → P i t := by
  have b : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ box, inside 2 i → P i t := by
    rw [Filter.eventually_all_finset]
    intro i _
    by_cases hi : inside 2 i
    · exact (hp i hi).mono fun _ e _ => e
    exact Eventually.of_forall fun _ hi' => False.elim (hi hi')
  refine b.mono fun _ all i hi => all i ?_ hi
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]
  intro a
  simpa using abs_le.mp (inc hi (show 2 ≤ 9 by decide) a)

theorem free_cost {i} (hi : central i) : bill 4 i 0 = 0 ∧ bill 5 i 0 = 0 := zero_cost hi

attribute [local irreducible] story q tag deficitCoeff charge deficit bill direct residual toll
  quiet fraction passes

theorem local_window (M : ℝ) {i : Site} (hi : central i) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → window (story t) M i := by
  have x := loaded hi
  have e4 := x.2.2.2.2.1
  have e5 := e4.trans x.2.2.2.2.2
  have z := free_cost hi
  have t4 := small hi M (n := 3) (by decide) z.1 e4
  have t5 := small hi M (n := 4) (by decide) z.2 e5
  have u := share_zero hi
  have s4 := share (n := 3) (i := i) (a := 3/100) (b := 4/100) u.1 u.2.1
  have s5 := share (n := 4) (i := i) (a := 8/1000) (b := 9/1000) u.2.2.1 u.2.2.2
  filter_upwards [passage hi,t4,t5,s4,s5] with t a b c d e ht
  exact ⟨a ht,b ht,c ht,d ht,e ht⟩

theorem simultaneous (M : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → departure (story t) M := by
  have w := finite_patch (P := fun i t => central i → 0 < t → window (story t) M i)
    (fun i _ => by
      by_cases hi : central i
      · exact (local_window M hi).mono fun _ e _ => e
      exact Eventually.of_forall fun _ h => False.elim (hi h))
  have g := finite_patch (P := fun i t => plane i = 2 → 0 < t →
      charge (story t 1) (story t 2) i < charge (story t 4) (story t 5) i)
    (fun i hi => by
      by_cases e : plane i = 2
      · exact (gain hi e).mono fun _ p _ => p
      exact Eventually.of_forall fun _ h => False.elim (e h))
  filter_upwards [w,g] with t a b ht
  exact ⟨natural t,(initial t).1,(initial t).2,fun i hi => a i hi.1 hi ht,
    fun i hi e => b i hi e ht⟩

/-- For every requested separation factor, one strictly positive amplitude works at
all sites and both readings. The amplitude may depend on the separation factor. -/
theorem later_departure (M : ℝ) (hM : 0 < M) :
    ∃ t : ℝ, 0 < t ∧ t < 1/M ∧ departure (story t) M := by
  have a : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t → departure (story t) M :=
    (simultaneous M).filter_mono nhdsWithin_le_nhds
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have c : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/M :=
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/M) : ∀ᶠ t in 𝓝 (0:ℝ), t < 1/M).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,ha,hb,hc⟩ := (a.and (b.and c)).exists
  exact ⟨t,hb,hc,ha hb⟩

end Dent.Late
