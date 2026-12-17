/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Bend

noncomputable section
namespace Dent.Spatial
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

/-- Onsite material contribution through the first three active layers. -/
def earlyLoad (s : ℕ → Slice) (k : ℕ) (i : Site) :=
  impulse k (fun n => if n ≤ 3 then wt ((s n).p i) * ((s n).c i).re else 0)
def localCoeff (t : ℝ) (k : ℕ) (i : Site) :=
  impulse k (fun n => if n ≤ 3 then wt ((mode n t).p i) *
    (radius t ((mode n t).c i)).re else 0)

theorem early_scale' (t k i) : earlyLoad (path t) k i = t^2*localCoeff t k i := by
  simp only [earlyLoad,path,encode,wt_scale,localCoeff,impulse]
  rw [mul_left_comm (t^2)]
  apply congrArg (fun r : ℝ => h^2*r)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by split <;> ring

theorem local_cont (k i) : Continuous (fun t => localCoeff t k i) := by
  let f := fun (j : ℕ) (t : ℝ) => ((k:ℝ)-j) *
    (if j+1 ≤ 3 then wt ((mode (j+1) t).p i) * (radius t ((mode (j+1) t).c i)).re else 0)
  have each (j) (_ : j ∈ Finset.range k) : Continuous (f j) := by
    have xp := (ms (j+1) i).1
    have xc := (ms (j+1) i).2
    unfold f
    by_cases hj : j+1 ≤ 3 <;> simp only [hj,↓reduceIte,radius] <;> fun_prop
  exact (continuous_finsetSum (Finset.range k) each).const_mul _

theorem early_only {i} (hi : inside 1 i) (k : ℕ) (hk : k ≤ 7) :
    Accounting.direct mode 0 k i = localCoeff 0 k i := by
  have e {n r : ℕ} {a : Col} (m : holds (mode n 0) n r a) (p : 1 ≤ r)
      (z : ∀ j : K, j.val ≤ 1 → a.u j = 0 ∧ a.v j = 0) : (mode n 0).p i = 0 := by
    have b (d) := z _ (limit_idx hi d)
    obtain ⟨x,y,_⟩ := m i (inc hi p)
    apply Complex.ext <;> simp [x,y,line,(b _).1,(b _).2]
  unfold Accounting.direct localCoeff impulse
  apply congrArg (fun r : ℝ => h^2*r)
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  by_cases hv : j+1 ≤ 3
  · simp [hv,reduced]
  have hp : (mode (j+1) 0).p i = 0 := by
    have c : j+1 = 4 ∨ j+1 = 5 ∨ j+1 = 6 ∨ j+1 = 7 := by omega
    rcases c with a|a|a|a <;> rw [a]
    · exact e m4 (by decide) (by decide)
    · exact e m5 (by decide) (by decide)
    · exact void6 (inc hi (by decide))
    · exact void7 (inc hi (by decide))
  simp [hv,reduced,hp,wt]

theorem original (t k i) : residual (path t) k i = t^2 * Accounting.direct mode t k i :=
  Accounting.projected mode t k i (update t) (baseline t i).1 (baseline t i).2

def surviving (s : ℕ → Slice) (M : ℝ) (k : ℕ) (i : Site) :=
  0 < residual s k i ∧ M*|residual s k i - earlyLoad s k i| < residual s k i ∧
  M*toll s (k+1) i < residual s k i

theorem positive_source {i} (hi : inside 1 i) : (mode 1 0).p i ≠ 0 := by
  intro e
  have p := (initial_flux hi).1
  simp [Q,charge,e] at p

attribute [local irreducible] path mode Q fee Late.direct Late.residual toll localCoeff earlyLoad Accounting.direct

theorem survives {i} (hi : inside 1 i) (M : ℝ) (k : ℕ) (hk : 0 < k) (le : k ≤ 7)
    (hz : fee (k+1) i 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → surviving (path t) M k i := by
  have c := Accounting.direct_cont mode ms k i
  have p := Accounting.direct_pos mode k hk i (positive_source hi)
  have e : |Accounting.direct mode 0 k i - localCoeff 0 k i| = 0 := by
    rw [early_only hi k le,sub_self,abs_zero]
  have a := dominates (c.sub (local_cont k i)).abs c e p M
  have b := dominates (fee_cont (k+1) i) c hz p M
  filter_upwards [opens c p,a,b] with t pos ha hb ht
  simp only [surviving,original,early_scale',f_eq,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg t)]
  exact ⟨mul_pos (sq_pos_of_pos ht) pos,ha ht,hb ht⟩

end Dent.Spatial
