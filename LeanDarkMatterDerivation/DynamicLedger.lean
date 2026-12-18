/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.DynamicClock

noncomputable section
namespace Dent.Dynamic
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.Compact (EqualAt)
open Dent.WakeTest.Scale (loading)

/-- Split the native energy into kinetic, onsite and three spatial contributions.
Both material rows and the live substrate spring are included. -/
theorem partition (x y : Duo) i :
    nativeEnergy (fields x) (fields y) i =
      siteKinetic x y i + onsiteEnergy (wt (x.c i)) (powerAt x i) +
      (grad (area (row x)) i / 722 + grad (area (probe x)) i / 722 + grad x.c i / 2) := by
  rw [WakeTest.Budget.transverse_energy]
  simp only [grad, Finset.sum_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have rev : wt (x.c (nb i j) - x.c i) = wt (x.c i - x.c (nb i j)) := by
    simp [wt, Complex.normSq_apply]
    ring
  rw [rev]
  ring

def stored (y z : Duo) (i : Site) :=
  wt (z.c i-y.c i)/(2*h^2) + (wt (y.c i)-361)^6/(4*19^8) +
    grad y.c i/2 + 3*(powerAt y i)^2/4

/-- The existing directed regional flux, with the owning site and direction separate. -/
def bondDifference (f : Site → ℝ) (i : Site) (j : C19Neighbor) : ℝ :=
  Inference.Region.flux f (i, j)

def transfer (f : Field) (i : Site) :=
  ∑ j, bondDifference (fun k => wt (f k)) i j

def edge (y : Duo) (i : Site) :=
  (transfer (area (row y)) i + transfer (area (probe y)) i)/722

theorem paid (y z : Duo) (i) : 3*(powerAt y i)^2/4 ≤ stored y z i := by
  have a : 0 ≤ grad y.c i := Finset.sum_nonneg fun j _ =>
    mul_nonneg (weight_pos j).le (Complex.normSq_nonneg _)
  have b : 0 ≤ wt (z.c i-y.c i) := Complex.normSq_nonneg _
  unfold stored
  exact le_add_of_nonneg_left (by positivity)

theorem transfer_eq (f : Field) i :
    transfer f i = 2*(star (f i)*lap f i).re - grad f i := by
  rw [Rows.identity,transfer,show ∀ a b : ℝ, a-(b+a) = -b from fun a b => by ring,
      ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bondDifference, Inference.Region.flux]
  ring

theorem space (y z : Duo) i :
    loading y i/2 - nativeEnergy (fields y) (fields z) i =
      edge y i - motion y z i - stored y z i + (powerAt y i)^2/2 := by
  rw [partition, edge, transfer_eq, transfer_eq]
  unfold loading motion stored siteKinetic onsiteEnergy powerAt h
  ring

theorem local_balance (x y : Duo) i :
    observed x y (tick x y) i - nativeEnergy (fields y) (fields (tick x y)) i =
      endpoint x y i - endpoint y (tick x y) i + edge y i - stored y (tick x y) i := by
  have a := space y (tick x y) i
  have b := endpoint_identity x y (tick x y) i
  rw [readout] at b ⊢
  linarith only [a,b]

/-- A change of phase across the cut is allowed if the powers agree. -/
theorem zero_transfer_of_equal_power (A : Finset Site) (f : Field)
    (a : ∀ i ∈ A, ∀ j, nb i j ∉ A → wt (f i) = wt (f (nb i j))) :
    ∑ i ∈ A, transfer f i = 0 := by
  have k := Inference.Region.cancel A (fun i => wt (f i))
  rw [Inference.Region.internal, Finset.sum_filter, Finset.sum_product] at k
  rw [← k]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  by_cases m : nb i j ∈ A
  · simp [Inference.Region.back, m, bondDifference]
  · simp [Inference.Region.back, m, bondDifference, Inference.Region.flux, a i hi j m]

/-- The original equal-field criterion follows by taking squared amplitudes. -/
theorem zero_transfer (A : Finset Site) (f : Field)
    (a : ∀ i ∈ A, ∀ j, nb i j ∉ A → f i = f (nb i j)) :
    ∑ i ∈ A, transfer f i = 0 := by
  exact zero_transfer_of_equal_power A f fun i hi j hj => congrArg wt (a i hi j hj)

/-- Vanishing material rows on both ends of every outgoing bond suffice.
The substrate may have arbitrary complex values there. -/
theorem zero_edge_of_zero_material (A : Finset Site) (y : Duo)
    (a : ∀ i ∈ A, ∀ j, nb i j ∉ A →
      (y.p i = 0 ∧ y.u i = 0) ∧ (y.p (nb i j) = 0 ∧ y.u (nb i j) = 0)) :
    ∑ i ∈ A, edge y i = 0 := by
  have r : ∑ i ∈ A, transfer (area (row y)) i = 0 := by
    apply zero_transfer_of_equal_power
    intro i hi j hj
    obtain ⟨l, u⟩ := a i hi j hj
    simp [area, row, l.1, u.1]
  have p : ∑ i ∈ A, transfer (area (probe y)) i = 0 := by
    apply zero_transfer_of_equal_power
    intro i hi j hj
    obtain ⟨l, u⟩ := a i hi j hj
    simp [area, probe, l.2, u.2]
  simp only [edge, ← Finset.sum_div, Finset.sum_add_distrib, r, p, add_zero, zero_div]

/-- Compatibility with the stronger quiet-rim hypothesis. -/
theorem zero_edge (A : Finset Site) (y : Duo)
    (a : ∀ i ∈ A, ∀ j, nb i j ∉ A → EqualAt y Compact.quiet i ∧ EqualAt y Compact.quiet (nb i j)) :
    ∑ i ∈ A, edge y i = 0 := by
  apply zero_edge_of_zero_material
  intro i hi j hj
  obtain ⟨l, u⟩ := a i hi j hj
  exact ⟨⟨l.1, l.2.1⟩, ⟨u.1, u.2.1⟩⟩

end Dent.Dynamic
