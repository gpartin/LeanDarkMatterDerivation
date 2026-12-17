/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Departure

noncomputable section
namespace Dent.Late
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter

/-- Only the local Ψ term on layers 1 and 2, with the exact centered time weights.
This excludes every bond, the well and all subsequent forcing. -/
def deposit (s : ℕ → Slice) (k : ℕ) (i : Site) :=
  h^2 * (k * (wt ((s 1).p i) * ((s 1).c i).re) +
    ((k:ℝ)-1) * (wt ((s 2).p i) * ((s 2).c i).re))

def early (t : ℝ) (k : ℕ) (i : Site) :=
  h^2 * (k * (wt ((q 1 t).p i) * (radius t ((q 1 t).c i)).re) +
    ((k:ℝ)-1) * (wt ((q 2 t).p i) * (radius t ((q 2 t).c i)).re))

theorem early_scale (t : ℝ) (k : ℕ) (i : Site) :
    deposit (story t) k i = t^2*early t k i := by
  simp only [deposit,story,encode,wt_scale,early]
  ring

theorem early_cont (k : ℕ) (i : Site) :
    Continuous (fun t => early t k i) := by
  have cont (n : ℕ) : Continuous (fun t => wt ((q n t).p i) * (radius t ((q n t).c i)).re) := by
    have xp := (sc n i).1
    have xc := (sc n i).2
    simp only [radius]
    fun_prop
  exact (((cont 1).const_mul (k:ℝ)).add ((cont 2).const_mul ((k:ℝ)-1))).const_mul (h^2)

theorem origin_zero {i : Site} (hi : central i) :
    direct 0 3 i = early 0 3 i ∧ direct 0 4 i = early 0 4 i := by
  have a : (q 3 0).p i = 0 := by rw [(hit3 i (inc hi.1 (by decide))).1,center hi]; rfl
  have b : (q 4 0).p i = 0 := by rw [(hit4 i (inc hi.1 (by decide))).1,center hi]; rfl
  simp [early,direct,impulse,Finset.sum_range_succ,reduced,radius,a,b,wt]

def retained (s : ℕ → Slice) (k : ℕ) (i : Site) (M : ℝ) :=
  M * |residual s k i - deposit s k i| < residual s k i

attribute [local irreducible] story q residual direct early deposit

theorem comes_from_load {i : Site} (hi : central i) (M : ℝ) {k : ℕ}
    (hk : 0 < k) (he : direct 0 k i = early 0 k i) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → retained (story t) k i M := by
  have c := direct_cont k i
  have a : |direct 0 k i - early 0 k i| = 0 := by rw [he,sub_self,abs_zero]
  have b := dominates (c.sub (early_cont k i)).abs c a (direct_pos k hk i (loaded hi).1) M
  refine b.mono fun t H ht => ?_
  rw [retained,projected,early_scale,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg t)]
  exact H ht

/-- One weak but finite history satisfies both the energy separation and the
independent signed accounting. All comparisons are in native lattice units. -/
theorem memory_after_departure (M : ℝ) (hm : 0 < M) :
    ∃ t : ℝ, 0 < t ∧ t < 1/M ∧ departure (story t) M ∧
      ∀ i, central i → retained (story t) 3 i M ∧ retained (story t) 4 i M := by
  have z := finite_patch (P := fun i t => central i → 0 < t →
      retained (story t) 3 i M ∧ retained (story t) 4 i M)
    (fun i _ => by
      by_cases hi : central i
      · have a := comes_from_load hi M (k := 3) (by decide) (origin_zero hi).1
        have b := comes_from_load hi M (k := 4) (by decide) (origin_zero hi).2
        exact (a.and b).mono fun _ H _ ht => ⟨H.1 ht,H.2 ht⟩
      exact Eventually.of_forall fun _ h => False.elim (hi h))
  have a := ((simultaneous M).and z).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have c : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/M :=
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/M) : ∀ᶠ t in 𝓝 (0:ℝ), t < 1/M).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,⟨ha,hz⟩,hb,hc⟩ := (a.and (b.and c)).exists
  exact ⟨t,hb,hc,ha hb,fun i hi => hz i hi.1 hi hb⟩

end Dent.Late
