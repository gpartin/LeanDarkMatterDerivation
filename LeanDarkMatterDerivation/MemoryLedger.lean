/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.MemoryBoundary

noncomputable section
namespace Dent.WakeTest.Memory
open Dent.Ring.Return Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G


open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2
open Dent.Inference.Region (ball enclosed boundary gather member outward)

/-- All terms are evaluated on the free trajectory. The ledger does
not feed its remainder into another update. -/
def past (i : Site) := (field true 4).c i - carrier (field true 3) i
def memory (i : Site) := (‖(field false 4).c i‖ - ‖past i‖) / χref
def refill (i : Site) := (‖past i‖ - ‖(field true 4).c i‖) / χref

theorem components (i) :
    past i = 2*(field true 3).c i - (field true 2).c i +
      (h:ℂ)^2 * ac (probe (field true 3)) i := by
  have eq : field true 4 = tick (field true 2) (field true 3) := rfl
  rw [past,eq]
  simp only [tick,reaction,carrier,ac,row,probe];push_cast;ring

theorem after_origin : memory O = saved / χref := rfl

theorem add_up : report 4 = enclosed ball memory + enclosed ball refill := by
  have g (i) : signal 4 i = memory i + refill i := by
    rw [signal_eq,gap,memory,refill];ring
  simp only [report,boundary,Inference.Region.crossing,g,add_sub_add_comm,mul_add,
    show ∀ (p : Prop) [Decidable p] (a b : ℝ),
      (if p then 0 else a + b) = (if p then 0 else a) + (if p then 0 else b)
      from fun p _ a b => by split <;> simp,Finset.sum_add_distrib]

theorem low_bound {m l : ℤ} {a b : G} {z w : ℂ} (pos : 0 < m)
    (x : a.val = m*z) (y : b.val = m*w) (k : l*m < 10000*low a b) :
    (l:ℝ)/10000 < ‖z‖ - ‖w‖ := by
  have mp : (0:ℝ) < m := by exact_mod_cast pos
  have a' := (bounds a).1
  have b' := (bounds b).2
  rw [x,norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp] at a'
  rw [y,norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp] at b'
  have l' : (l:ℝ)*m < 10000*((a.x:ℝ)-(|(b.x:ℝ)|+|(b.y:ℝ)|)) := by
    unfold low at k;exact_mod_cast k
  apply (mul_lt_mul_iff_right₀ mp).mp
  linarith

theorem upper_bound {m u : ℤ} {a b : G} {z w : ℂ} (pos : 0 < m)
    (x : a.val = m*z) (y : b.val = m*w) (k : 10000*high a b < u*m) :
    ‖z‖ - ‖w‖ < (u:ℝ)/10000 := by
  have h : -u*m < 10000*low b a := by unfold low;unfold high at k;linarith
  have t := low_bound pos y x h
  rw [Int.cast_neg] at t;linarith

theorem positive_cut (g : Site → ℝ) (a b u : ℝ)
    (p : a/χref < g R)
    (q : ∀ j : C19Neighbor, j ≠ 0 → b/χref < g (nb O j))
    (r : ∀ j k, nb (nb O j) k ∉ ball → g (nb (nb O j) k) < u/χref)
    (cost : 0 < 10*(a-u)+230*(b-u)) : 0 < enclosed ball g := by
  let m (j : C19Neighbor) := ((if j = 0 then a else b)-u)/χref
  have h (j : C19Neighbor) :
      (if j.val < 6 then 10 else 15 : ℝ)*m j ≤ Inference.Region.crossing ball g (nb O j) := by
    rw [← outward,Finset.sum_mul,Inference.Region.crossing]
    apply Finset.sum_le_sum
    intro k _
    by_cases w : nb (nb O j) k ∈ ball
    · simp [w]
    simp only [w,ite_false]
    apply mul_le_mul_of_nonneg_left _ (by unfold c19Weight;split <;> norm_num)
    have t : (if j = 0 then a else b)/χref < g (nb O j) := by
      split
      · rename_i e;subst j;exact p
      · exact q j (by assumption)
    rw [show m j = _ from sub_div _ _ _]
    exact (sub_lt_sub t (r j k w)).le
  rw [boundary,gather,show Inference.Region.crossing ball g O = 0 by
    simp [Inference.Region.crossing,member],zero_add]
  refine mul_pos (mul_pos (by norm_num) background_interior.2.1)
    (lt_of_lt_of_le ?_ (Finset.sum_le_sum fun j _ => h j))
  norm_num [m,Fin.sum_univ_succ]
  linarith only [cost]

end Dent.WakeTest.Memory
