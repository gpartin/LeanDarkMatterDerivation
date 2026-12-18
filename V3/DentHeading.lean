import DentCone
import DentDirection
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


open Filter Topology

/-- Aperture within l depth units of the fastest possible arrival. -/
def window (D : Patch) (n l : ℕ) : Patch :=
  D.filter fun i => 2*(n:ℤ) - l ≤ depth i

def moment (q : History) (D : Patch) (n l : ℕ) (x : CubicSite → ℤ) :=
  ∑ i ∈ window D n l, (x i : ℝ) * Carrier.energy q (n+2) i

/-- Signed centroid slope in lattice coordinates. Empty windows have value zero. -/
def slopeAt (q : History) (D : Patch) (n l : ℕ) :=
  moment q D n l (fun i => 1 - i 0) / moment q D n l depth

variable {a : Probe} {d : ℝ} {q : History}

theorem slopeBound (s : Passage a d q) (D : Patch) (n l : ℕ) (hn : 0 < n) (hl : l ≤ n) :
    |slopeAt q D n l| ≤ ((l:ℝ)+5) / n := by
  let B := ((l:ℝ)+5)/n
  have bp : 0 < B := by unfold B; positivity
  have h : |moment q D n l (fun i => 1 - i 0)| ≤ B * moment q D n l depth := by
    unfold moment
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    by_cases z : Carrier.energy q (n+2) i = 0
    · simp [z]
    have r := s.supportBound n i z
    unfold reach at r
    have m := (Finset.mem_filter.mp hi).2
    rw [abs_mul,abs_of_nonneg (Carrier.positive _ _ _),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Carrier.positive _ _ _)
    calc
      _ ≤ B * n := by
        unfold B
        rw [div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
        exact_mod_cast (show |1-i 0| ≤ (l:ℤ)+5 by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast (show (n:ℤ) ≤ depth i by omega)) bp.le
  unfold slopeAt
  rw [abs_div]
  by_cases z : moment q D n l depth = 0
  · simp only [z, abs_zero,div_zero]; exact bp.le
  exact (div_le_iff₀ (abs_pos.mpr z)).mpr
    (h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) bp.le))

/-- Even a growing front window cannot keep a nonzero centroid slope if its lag
is sublinear. This places no sign restriction on the slower interior. -/
theorem noFrontAngle (s : Passage a d q) (D : ℕ → Patch) (l : ℕ → ℕ)
    (hl : Tendsto (fun n => (l n : ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => slopeAt q (D n) n (l n)) atTop (𝓝 0) := by
  have b : Tendsto (fun n : ℕ => ((l n:ℝ)+5)/n) atTop (𝓝 0) := by
    simpa only [add_div,add_zero] using hl.add
      ((tendsto_const_nhds (x := (5:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ b
  filter_upwards [eventually_gt_atTop (0:ℕ),hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn m
  apply slopeBound s _ _ _ hn
  have hf : (l n:ℝ) / n < 1 := m
  exact_mod_cast ((div_lt_one (by positivity : (0:ℝ)<n)).mp hf).le


/-- One and the same pair of free histories satisfies the crossing, persistence,
and vanishing relative slope tests. The aperture may vary with distance. -/
theorem paired : ∃ e : ℝ, 0 < e ∧
    (∀ D, wide D → Persistent (sampleProbe e) D) ∧
    ∀ (D : ℕ → Patch) (l : ℕ → ℕ), Tendsto (fun n => (l n : ℝ)/n) atTop (𝓝 0) →
      Tendsto (fun n => slopeAt (actual (sampleProbe e)) (D n) n (l n) -
        slopeAt (comparison (sampleProbe e)) (D n) n (l n)) atTop (𝓝 0) := by
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,h,k⟩ := (pos.and persistenceBand).exists
  refine ⟨e,h,k,?_⟩
  intro D l hl
  have u := noFrontAngle (actualPass (sampleProbe e)) D l hl
  have v := noFrontAngle (controlPass (sampleProbe e)) D l hl
  simpa only [sub_zero] using u.sub v

end DentOptics
