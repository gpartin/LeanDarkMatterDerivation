/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Decoder

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

open V37WeakSourceBalance

def matchesAt (x y : Slice) (i : Dent.Site) := x.p i = y.p i ∧ x.c i = y.c i

private theorem neighbors_match {y w : Slice} (hy : ∀ᶠ i in cofinite, matchesAt y w i) :
    ∀ᶠ i in cofinite, ∀ d, matchesAt y w (nb i d) := by
  apply Filter.eventually_all.mpr
  intro d
  have inj : Function.Injective (fun i => nb i d) :=
    Function.LeftInverse.injective (g := fun i => nb i (c19Reverse d))
      (fun i => infiniteGeometry.neighbor_reverse i d)
  exact inj.tendsto_cofinite.eventually hy

private theorem lap_match {y w : Slice} {i : Dent.Site} (b : matchesAt y w i)
    (c : ∀ d, matchesAt y w (nb i d)) : lap y.c i = lap w.c i := by
  rw [mean_lap,mean_lap,b.2]; simp only [fun d => (c d).2]

/-- The aligned clock family only depends on the neighboring χ samples. -/
theorem propagate {x y v w : Slice} (hx : ∀ᶠ i in cofinite, matchesAt x v i)
    (hy : ∀ᶠ i in cofinite, matchesAt y w i) :
    ∀ᶠ i in cofinite, matchesAt (advance x y) (advance v w) i := by
  filter_upwards [hx,hy,neighbors_match hy] with i a b c
  simp only [matchesAt,advance,a.1,a.2,b.1,b.2,lap_match b c,and_self]

def localized (s r : ℕ → Slice) (n : ℕ) := ∀ᶠ i in cofinite, matchesAt (s n) (r n) i

theorem finite_support {s r : ℕ → Slice} (u : localized s r 0) (v : localized s r 1)
    (eq : ∀ n, s (n+2) = advance (s n) (s (n+1)) ∧ r (n+2) = advance (r n) (r (n+1)))
    (n : ℕ) : localized s r n := by
  induction n using Nat.twoStepInduction with
  | zero => exact u
  | one => exact v
  | more n a b =>
    unfold localized
    rw [(eq n).1,(eq n).2]
    exact propagate a b

/-- At fixed finite time an initially compact disturbance cannot change a
nonzero asymptotic 1/r coefficient. A joint time-distance limit is different. -/
theorem distant {s r : ℕ → Slice} {n : ℕ} (e : localized s r n)
    (read : ℂ → ℝ) :
    Tendsto (fun i => latticeRadius i * (read ((s n).c i) - read ((r n).c i)))
      cofinite (𝓝 0) := by
  apply (tendsto_const_nhds (x := (0:ℝ))).congr'
  filter_upwards [e] with i b
  simp [b.2]

theorem outer_control (q s : ℝ) (n : ℕ) : localized (path q s) (path q 0) n := by
  have c : ∀ᶠ i : Dent.Site in cofinite, i ≠ O := by
    rw [eventually_cofinite]
    simp
  apply finite_support _ _ (fun k => ⟨by rw [path,stream],by rw [path,stream]⟩)
  · filter_upwards [c] with i hi
    exact ⟨(untouched q s i hi).1,(unmarked q s i).1⟩
  · filter_upwards [c] with i hi
    exact ⟨(untouched q s i hi).2,(unmarked q s i).2.1⟩

theorem zero_tail (q s : ℝ) (n : ℕ) :
    Tendsto (fun i => latticeRadius i *
      (V37CycleClockLoad.clock (state (path q 0 n)) i - V37CycleClockLoad.clock (state (path q s n)) i))
      cofinite (𝓝 0) := by
  apply (tendsto_const_nhds (x := (0:ℝ))).congr'
  filter_upwards [outer_control q s n] with i e
  simp [V37CycleClockLoad.clock,V37CycleClockLoad.y,state,e.2]

private theorem point_propagate {x y v w : Slice} (hx : ∀ᶠ i in cofinite, matchesAt x v i)
    (hy : ∀ᶠ i in cofinite, matchesAt y w i) :
    ∀ᶠ i in cofinite, matchesAt (step h x y) (step h v w) i := by
  filter_upwards [hx,hy,neighbors_match hy] with i a b c
  have l : lap (area y) i = lap (area w) i := by
    rw [mean_lap,mean_lap]; simp only [area,b.1,b.2,fun d => (c d).1,fun d => (c d).2]
  simp only [matchesAt,step,ap,ac,a.1,a.2,b.1,b.2,lap_match b c,l,and_self]

theorem point_no_tail (t : ℝ) (n : ℕ) :
    Tendsto (fun i => latticeRadius i *
      (reading (Point.pulse t n) i - reading (Point.pulse 0 n) i))
      cofinite (𝓝 0) := by
  have c : ∀ᶠ i : Dent.Site in cofinite, i ≠ O := by rw [eventually_cofinite]; simp
  have e : localized (Point.pulse t) (Point.pulse 0) n := by
    -- Only the independent point launch uses transverse area transport.
    induction n using Nat.twoStepInduction with
    | zero =>
      filter_upwards [c] with i hi
      have a := (Point.alone t hi).1
      have b := (Point.alone 0 hi).1
      exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
    | one =>
      filter_upwards [c] with i hi
      have a := (Point.alone t hi).2
      have b := (Point.alone 0 hi).2
      exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
    | more n a b =>
      unfold localized
      rw [Point.next t n,Point.next 0 n]
      exact point_propagate a b
  apply (tendsto_const_nhds (x := (0:ℝ))).congr'
  filter_upwards [e] with i b
  simp [reading,V37CycleClockLoad.clock,V37CycleClockLoad.y,native,b.2]

end Dent.Inference
