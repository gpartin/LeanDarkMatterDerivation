/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CompactSource

noncomputable section
namespace Dent.Compact
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Dent.Late (inside)

def rim (k : ℕ) : Site := ![0,k,0]

theorem rim_bond (k : ℕ) (hk : 1 ≤ k) (j : C19Neighbor) :
    outflux h (row (trial k travel 1)) (rim k) j =
      if c19Coord 0 j = 0 ∧ c19Coord 1 j = -1 then
        2*h^2*c19Weight j else 0 := by
  have h0 : inside k (rim k) := by
    intro a;fin_cases a <;> simp [rim]
  have bound : ∀ a j, |c19Coord a j| ≤ 1 := by decide
  have off : inside k (nb (rim k) j) ↔ c19Coord 1 j ≤ 0 := by
    constructor
    · intro u
      have q : |(k:ℤ) + c19Coord 1 j| ≤ k := u 1
      have := (abs_le.mp q).2
      omega
    · intro a i
      change |rim k i + c19Coord i j| ≤ (k:ℤ)
      apply abs_le.mpr
      have z := abs_le.mp (bound i j)
      fin_cases i <;> simp [rim] at z ⊢ <;> omega
  have x : nb (rim k) j 0 = c19Coord 0 j := zero_add _
  have y : nb (rim k) j 1 = (k:ℤ) + c19Coord 1 j := rfl
  have f : (-I)^k * I^k = 1 := by rw [← mul_pow,neg_mul,Complex.I_mul_I,neg_neg,one_pow]

  simp only [outflux,row,area,(source k travel _).2.2.2.2.2,(source k travel _).2.1,
    ite_eq_left h0,off,x,y,show rim k 0 = 0 from rfl,show rim k 1 = k from rfl,spot]
  simp only [travel]
  have t := abs_le.mp (bound 1 j)
  by_cases m : c19Coord 0 j = 0
  · have cases : c19Coord 1 j = -1 ∨ c19Coord 1 j = 0 ∨ c19Coord 1 j = 1 := by omega
    rcases cases with a|a|a
    · simp only [a,m,down]
      norm_num [star_mul,Complex.star_def]
      apply_fun Complex.re at f
      rw [Complex.mul_re,Complex.one_re] at f
      linear_combination (2*h^2*c19Weight j)*f
    · norm_num [m,a]
      right
      apply_fun Complex.im at f
      rw [Complex.mul_im,Complex.one_im] at f
      linear_combination 361*f
    · norm_num [m,a]
  · simp [m]

theorem edge_transport (k : ℕ) (hk : 1 ≤ k) :
    (∑ j, outflux h (row (trial k travel 1)) (rim k) j) = 8*h^2 := by
  simp only [rim_bond k hk]
  norm_num [Fin.sum_univ_succ,c19Coord,c19Weight]
  ring

end Dent.Compact
