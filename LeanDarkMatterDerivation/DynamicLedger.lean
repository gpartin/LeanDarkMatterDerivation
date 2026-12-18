/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.DynamicClock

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

def stored (y z : Duo) (i : Site) :=
  wt (z.c i-y.c i)/(2*h^2) + (wt (y.c i)-361)^6/(4*19^8) +
    grad y.c i/2 + 3*(powerAt y i)^2/4
def transfer (f : Field) (i : Site) :=
  ∑ j, c19Weight j * (wt (f i) - wt (f (nb i j)))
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
  exact Finset.sum_congr rfl fun j _ => by ring

theorem space (y z : Duo) i :
    loading y i/2 - nativeEnergy (fields y) (fields z) i =
      edge y i - motion y z i - stored y z i + (powerAt y i)^2/2 := by
  have r : Rows.remainder y i = grad (area (probe y)) i/722 + grad y.c i/2 := by
    rw [Rows.remainder,grad,grad,Finset.sum_div,Finset.sum_div,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show wt (y.c (nb i j)-y.c i) = wt (y.c i-y.c (nb i j)) by
      simp [wt,Complex.normSq_apply];ring]
    ring
  rw [Rows.partition,r,edge,transfer_eq,transfer_eq]
  unfold loading motion stored powerAt h
  ring

theorem local_balance (x y : Duo) i :
    observed x y (tick x y) i - nativeEnergy (fields y) (fields (tick x y)) i =
      endpoint x y i - endpoint y (tick x y) i + edge y i - stored y (tick x y) i := by
  have a := space y (tick x y) i
  have b := endpoint_identity x y (tick x y) i
  rw [readout] at b ⊢
  linarith only [a,b]

theorem zero_transfer (A : Finset Site) (f : Field)
    (a : ∀ i ∈ A, ∀ j, nb i j ∉ A → f i = f (nb i j)) :
    ∑ i ∈ A, transfer f i = 0 := by
  have k := Inference.Region.cancel A (fun i => wt (f i))
  rw [Inference.Region.internal,Finset.sum_filter,Finset.sum_product] at k
  simp only [Inference.Region.back,Inference.Region.flux] at k
  rw [← k]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  by_cases m : nb i j ∈ A
  · simp [m]
  · simp [m,a i hi j m]

theorem zero_edge (A : Finset Site) (y : Duo)
    (a : ∀ i ∈ A, ∀ j, nb i j ∉ A → EqualAt y Compact.quiet i ∧ EqualAt y Compact.quiet (nb i j)) :
    ∑ i ∈ A, edge y i = 0 := by
  have r : ∑ i ∈ A, transfer (area (row y)) i = 0 := by
    apply zero_transfer
    intro i hi j hj
    obtain ⟨l,u⟩ := a i hi j hj
    simp [area,row,l.1,u.1,Compact.quiet]
  have p : ∑ i ∈ A, transfer (area (probe y)) i = 0 := by
    apply zero_transfer
    intro i hi j hj
    obtain ⟨l,u⟩ := a i hi j hj
    simp [area,probe,l.2.1,u.2.1,Compact.quiet]
  simp only [edge,← Finset.sum_div,Finset.sum_add_distrib,r,p,add_zero,zero_div]

end Dent.Dynamic
