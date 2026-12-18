/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.DynamicLedger

noncomputable section
namespace Dent.Dynamic
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (EqualAt clip tick_eq inward)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.WakeTest.Scale (beat loading drive live)
open Dent.WakeTest.Budget (measure)

open Dent.Compact (quiet enclosure mem_box)

theorem support (k : ℕ) (a b : Duo) (n : ℕ) :
    ∀ {i}, ¬ inside (k+n) i → EqualAt (history (clip k a) (clip k b) n) quiet i := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro i hi
    rw [Nat.add_zero] at hi
    simp [history,EqualAt,clip,quiet,hi]
  | one =>
    intro i hi
    have z : ¬ inside k i := fun h => hi (inc h (by omega))
    simp [history,EqualAt,clip,quiet,z]
  | more n l m =>
    intro i hi
    have a1 := l (i := i) (fun b => hi (inc b (by omega)))
    have a2 := m (i := i) (fun b => hi (inc b (by omega)))
    rw [← Compact.still]
    refine tick_eq a1 a2 ?_
    intro j
    apply m
    intro w
    have z := outer w (c19Reverse j)
    unfold nb at z
    rw [infiniteGeometry.neighbor_reverse] at z
    exact hi (inc z (by omega))

def excess (w : ℕ → Duo) (n : ℕ) i :=
  observed (w n) (w (n+1)) (w (n+2)) i -
    nativeEnergy (fields (w (n+1))) (fields (w (n+2))) i
def reserve (w : ℕ → Duo) (n : ℕ) i := endpoint (w n) (w (n+1)) i
def chargeOff (w : ℕ → Duo) (n : ℕ) i := stored (w (n+1)) (w (n+2)) i
def whole (k : ℕ) (a b : Duo) := history (clip k a) (clip k b)

theorem rim (k a b n r) (hr : k+n+2 ≤ r) :
    ∑ i ∈ enclosure r, edge (whole k a b (n+1)) i = 0 := by
  apply zero_edge_of_zero_material
  intro i _ j hj
  have t : ¬inside r (nb i j) := fun h => hj ((mem_box _ _).mpr h)
  have l := support k a b (n+1) (i := i) (fun v => t (inc (outer v j) (by omega)))
  have u := support k a b (n+1) (i := nb i j) (fun v => t (inc v (by omega)))
  exact ⟨⟨l.1, l.2.1⟩, ⟨u.1, u.2.1⟩⟩

def sumAt (r : ℕ) (f : Site → ℝ) := ∑ i ∈ enclosure r, f i
theorem instant (k a b n r) (hr : k+n+2 ≤ r) :
    let w := whole k a b
    sumAt r (excess w n) + sumAt r (chargeOff w n) =
      sumAt r (reserve w n) - sumAt r (reserve w (n+1)) := by
  let w := whole k a b
  have e (i) : excess w n i + chargeOff w n i =
      reserve w n i - reserve w (n+1) i + edge (w (n+1)) i := by
    have step : w (n+2) = tick (w n) (w (n+1)) := rfl
    rw [excess,chargeOff,reserve,reserve,step,local_balance];ring
  change sumAt r (excess w n) + sumAt r (chargeOff w n) = _
  simp only [sumAt,← Finset.sum_add_distrib,e]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,rim k a b n r hr,add_zero]

theorem window (k a b N r) (hr : k+N+1 ≤ r) :
    let w := whole k a b
    (∑ n ∈ Finset.range N, sumAt r (excess w n)) +
      (∑ n ∈ Finset.range N, sumAt r (chargeOff w n)) =
      sumAt r (reserve w 0) - sumAt r (reserve w N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    dsimp only
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have h := instant k a b n r (by omega)
    have j := ih (by omega)
    dsimp only at h j
    linarith only [h,j]

theorem criterion (k a b N r) (hr : k+N+1 ≤ r) :
    let w := whole k a b
    0 < (∑ n ∈ Finset.range N, sumAt r (excess w n)) ↔
      sumAt r (reserve w N) + (∑ n ∈ Finset.range N, sumAt r (chargeOff w n)) <
        sumAt r (reserve w 0) := by
  have e := window k a b N r hr
  dsimp only at e ⊢
  constructor <;> intro h <;> linarith only [e,h]

theorem no_cycle_surplus (k a b N r) (hr : k+N+1 ≤ r) :
    let w := whole k a b
    sumAt r (reserve w 0) ≤ sumAt r (reserve w N) →
      (∑ n ∈ Finset.range N, sumAt r (excess w n)) ≤ 0 := by
  let w := whole k a b
  have p : 0 ≤ ∑ n ∈ Finset.range N, sumAt r (chargeOff w n) :=
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun i _ =>
      (show 0 ≤ 3*(powerAt (w (n+1)) i)^2/4 by positivity).trans (paid _ _ _)
  have e := window k a b N r hr
  dsimp only at e ⊢
  intro h
  unfold w at p
  linarith only [p,h,e]

end Dent.Dynamic
