/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Launch

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


abbrev Profile := ℤ → ℂ
def flat (u : Profile) : Field := fun i => u (i 0)
def along (u : Profile) : Field := fun i => u (i 0) * I ^ i 1

theorem up (n : ℤ) : I ^ (n + 1) = I ^ n * I := zpow_add₀ Complex.I_ne_zero _ _ |>.trans (by simp)
theorem down (n : ℤ) : I ^ (n + -1) = I ^ n * (-I) := by
  rw [zpow_add₀ Complex.I_ne_zero];simp

set_option maxHeartbeats 1200000 in
theorem flat_lap (u : Profile) (i : Site) :
    lap (flat u) i = 12*u (i 0) - 6*(u (i 0 + -1) + u (i 0 + 1)) := by
  rw [mean_lap]
  norm_num [flat,nb,infiniteGeometry,c19Coord,c19Weight,Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 1200000 in
theorem along_lap (u : Profile) (i : Site) :
    lap (along u) i =
      (20*u (i 0) - 4*(u (i 0 + -1) + u (i 0 + 1))) * I ^ i 1 := by
  rw [mean_lap]
  norm_num [along,nb,infiniteGeometry,c19Coord,c19Weight,Fin.sum_univ_succ,up,down]
  ring

def stripe (x : ℤ) : ℂ := if x % 2 = 0 then I ^ x else 0

theorem cancel (x : ℤ) : stripe (x + -1) + stripe (x+1) = 0 := by
  unfold stripe
  rw [show (x + -1) % 2 = (x+1)%2 by omega,down,up]
  split <;> ring

theorem eig (p : ℂ) (i : Site) :
    lap (along (fun x => p * stripe x)) i = 20 * along (fun x => p * stripe x) i := by
  rw [along_lap,← mul_add,cancel]
  unfold along
  ring

theorem unitI (x : ℤ) : wt (I ^ x) = 1 := by
  simp [wt,Complex.normSq_eq_norm_sq]


end Dent.Sheets
