/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.WakeCriterion

noncomputable section
namespace Dent.WakeTest
open Dent.Ring.Return
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)

open G


def pt (y z : ℤ) : Site := ![0,y,z]

/-- Lower x is exterior. Positive flux enters the half-space of the pulse. -/
def edge (s : Duo) (i : Site) (j : C19Neighbor) := -outflux h (probe s) i j
def channel (s : Duo) (y z : ℤ) :=
  ∑ j : C19Neighbor, if c19Coord 0 j = -1 then edge s (pt y z) j else 0

def cutFlow (s : Duo) := ∑' y : ℤ, ∑' z : ℤ, channel s y z
def block := Finset.Icc (-1:ℤ) 1
def confines (s : Duo) := ∀ y z, y ∉ block ∨ z ∉ block → s.u (pt y z) = 0

theorem finite_cut (s : Duo) (q : confines s) :
    cutFlow s = ∑ y ∈ block, ∑ z ∈ block, channel s y z := by
  have a (y z) (d : y ∉ block ∨ z ∉ block) : channel s y z = 0 := by
    simp [channel,edge,outflux,probe,area,q y z d]
  rw [cutFlow,tsum_eq_sum (s := block)]
  · apply Finset.sum_congr rfl
    intro y _
    exact tsum_eq_sum fun z g => a y z (.inr g)
  · intro y g
    simp only [a y _ (.inl g),tsum_zero]

def totalDrive (s : Duo) :=
  ∑ y ∈ block, ∑ z ∈ block, ∑ j : C19Neighbor,
    if c19Coord 0 j = -1 then c19Weight j * drive s (pt y z) (nb (pt y z) j) else 0

theorem condition (s : Duo) (q : confines s) :
    0 < cutFlow s ↔ 0 < totalDrive s := by
  have a : cutFlow s = h^2*(2/361)*totalDrive s := by
    rw [finite_cut s q]
    simp only [totalDrive,channel,edge,split_current,Finset.mul_sum,mul_ite,mul_zero,mul_assoc]
  rw [a,mul_pos_iff_of_pos_left (show 0 < h^2*(2/361) by unfold h;norm_num)]

theorem crossing : ∀ j : C19Neighbor, c19Coord 0 j = -1 ↔
    j = 1 ∨ j = 6 ∨ j = 7 ∨ j = 10 ∨ j = 11 := by decide

theorem branches (s : Duo) (y z : ℤ) :
    channel s y z =
      edge s (pt y z) 1 + edge s (pt y z) 6 + edge s (pt y z) 7 +
      edge s (pt y z) 10 + edge s (pt y z) 11 := by
  have eq : Finset.univ.filter (fun j : C19Neighbor => c19Coord 0 j = -1) =
      {1,6,7,10,11} := by ext j; simp [crossing]
  rw [channel,← Finset.sum_filter,eq]
  norm_num [Finset.sum_insert]
  ring

end Dent.WakeTest
