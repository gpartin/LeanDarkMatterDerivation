/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Parity

noncomputable section
namespace Dent.Point
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

def burden (n : ℕ) (t : ℝ) := load (jet n t) (jet (n+1) t) O

theorem burden_cont (n : ℕ) : Continuous (burden n) := by
  have a := (smoothJet n O).1
  have b := (smoothJet (n+1) O).1
  unfold burden load wt
  simp only [Complex.normSq_apply]
  fun_prop

theorem burden_scale (n : ℕ) (t : ℝ) :
    load (pulse t n) (pulse t (n+1)) O = t^2 * burden n t := by
  simp only [load,pulse,encode,← mul_sub,wt_scale,burden]
  ring

attribute [local irreducible] jet pulse q0 charge depth tagAt deficit
theorem burden_positive (n : ℕ) : 0 < burden n 0 := by
  have p : (jet n 0).p O ≠ 0 := by
    intro e
    exact no_tag_node n (by rw [← tagZero]; simp [tagAt,charge,e])
  have z : 0 < wt ((jet n 0).p O) := by
    rw [wt,Complex.normSq_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr p)
  unfold burden load
  apply add_pos_of_pos_of_nonneg z
  exact div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)

/-- At a fixed delay, the two-layer load has a nonzero leading coefficient.
The comparison constant may deteriorate with delay. -/
theorem fixed_delay (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
      |deficit (pulse t n) O| + t^2 < K * load (pulse t n) (pulse t (n+1)) O := by
  let K := (|depth n O 0|+2) / burden n 0
  have b := burden_positive n
  have k : 0 < K := by unfold K; positivity
  have e : |depth n O 0|+1 < K*burden n 0 := by
    unfold K; rw [div_mul_cancel₀ _ b.ne']; linarith
  refine ⟨K,k,?_⟩
  filter_upwards [rising ((depthCont n O).abs.add (continuous_const (y := (1:ℝ))))
    ((continuous_const (y := K)).mul (burden_cont n)) e] with t q ht
  rw [scaleD,burden_scale,abs_mul,abs_of_nonneg (sq_nonneg t)]
  change |depth n O t|+1 < K * burden n t at q
  linarith only [mul_lt_mul_of_pos_left q (sq_pos_of_pos ht)]

/-- One constant and one small-amplitude window for every reading up to an
arbitrary finite horizon. No uniform claim as the horizon tends to infinity. -/
theorem finite_horizon (H : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ n ≤ H,
      |deficit (pulse t n) O| + t^2 < K * load (pulse t n) (pulse t (n+1)) O := by
  induction H with
  | zero =>
    obtain ⟨k,p,e⟩ := fixed_delay 0
    refine ⟨k,p,?_⟩
    filter_upwards [e] with t a ht n hn
    rw [show n = 0 by omega]
    exact a ht
  | succ H ih =>
    obtain ⟨a,p,e⟩ := ih
    obtain ⟨b,q,f⟩ := fixed_delay (H+1)
    refine ⟨max a b,lt_of_lt_of_le p (le_max_left _ _),?_⟩
    filter_upwards [e,f] with t c d ht n hn
    have l : 0 ≤ load (pulse t n) (pulse t (n+1)) O :=
      add_nonneg (Complex.normSq_nonneg _) (div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
    rcases Nat.eq_or_lt_of_le hn with r|r
    · subst n
      exact (d ht).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) l)
    exact (c ht n (by omega)).trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) l)

end Dent.Point
