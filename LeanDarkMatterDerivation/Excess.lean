/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Response
import LeanDarkMatterDerivation.Compensation

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

theorem bounds {g : ℝ → ℝ} {m l u : ℝ} (d : HasDerivAt g m 0) (lo : l < m) (hi : m < u) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), l*s < g s - g 0 ∧ g s - g 0 < u*s := by
  have z := d.tendsto_slope_zero_right
  filter_upwards [z.eventually (Ioo_mem_nhds lo hi),self_mem_nhdsWithin] with s e hs
  change 0 < s at hs
  simp only [zero_add,smul_eq_mul,← div_eq_inv_mul] at e
  exact ⟨(lt_div_iff₀ hs).mp e.1,(div_lt_iff₀ hs).mp e.2⟩

def apparent (s : ℝ) := decode (observed 5 s) O
def excess (q s : ℝ) := actual q s - actual q 0

theorem order {s x y z : ℝ} (hs : 0 < s)
    (hx : 4900*s < x ∧ x < 5000*s) (hy : 1900*s < y ∧ y < 2100*s)
    (hz : 29000*s < z ∧ z < 31000*s) :
    0 < y ∧ 2*y < x ∧ x < z := by
  refine ⟨?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 900000 in
theorem comparison : ∀ᶠ s in 𝓝[>] (0:ℝ),
    0 < excess 5 s ∧ 2*excess 5 s < apparent s ∧ apparent s < excess (-5) s := by
  obtain ⟨a,b,c,d,e,f⟩ := rates
  filter_upwards [bounds (dDecode 5) a b,bounds (dMeter 5) c d,
    bounds (dMeter (-5)) e f,self_mem_nhdsWithin] with s x y z hs
  change 0 < s at hs
  rw [quiet,sub_zero] at x
  exact order hs x y z

theorem local_reference (q s i) (e : i ≠ O) :
    V37CycleClockLoad.clock (state (path q s 2)) i = χref/19 := by
  have u := ordinary q s i e
  unfold observed at u
  linarith only [u]

theorem two_clock (q s) :
    observed q s O = 1 - V37CycleClockLoad.clock (state (path q s 2)) O /
      V37CycleClockLoad.clock (state (path q s 2)) R := by
  rw [local_reference _ _ _ R_ne]; rfl

theorem initial_excess (q s : ℝ) (hs : 0 < s) :
    wt ((path q 0 1).p O) < wt ((path q s 1).p O) := by
  change wt ((hit q 0).p O) < wt ((hit q s).p O)
  simp only [hit,mark,ite_true,boost_norm]
  apply mul_lt_mul_of_pos_left _ background_interior.1
  rw [← im2]
  nlinarith only [hs,sq_nonneg s,mul_nonneg (mul_nonneg (sq_nonneg wave.im)
    (sq_nonneg q)) (sq_nonneg s)]

theorem positive_clock (s : ℝ) (p : 0 < apparent s) : 0 < observed 5 s O := by
  rw [apparent,central] at p
  rw [read,show mark O s = s by simp [mark]]
  exact pos_of_mul_pos_right p (mul_nonneg (by norm_num) background_interior.2.1.le)

structure Reading (s : ℝ) : Prop where
  launch : ∀ q, Stage1.FreelyEvolves h (fun n => state (path q s n))
  control : ∀ q, Stage1.FreelyEvolves h (fun n => state (path q 0 n))
  initiallyUniform : ∀ q i, (path q s 0).c i = (path q 0 0).c i ∧
    (path q s 1).c i = (path q 0 1).c i
  compact : ∀ q i, i ≠ O →
    (path q s 0).p i = (path q 0 0).p i ∧ (path q s 1).p i = (path q 0 1).p i
  loaded : ∀ q, wt ((path q 0 1).p O) < wt ((path q s 1).p O)
  released : ∀ q i, (path q s 2).p i = (path q 0 2).p i
  dent : 0 < observed 5 s O
  indistinguishable : observed (-5) s = observed 5 s
  bias : 0 < excess 5 s ∧ 2*excess 5 s < apparent s ∧ apparent s < excess (-5) s
  compensated : apparent s + ∑ d, decode (observed 5 s) (nb O d) = 0
  noExterior : ∀ i, i ≠ O → observed 5 s i = 0

theorem residual_clock_bias :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Reading s := by
  filter_upwards [comparison,self_mem_nhdsWithin] with s b hs
  refine ⟨fun q => native_free q s,fun q => native_free q 0,
    fun q i => ⟨(unmarked q s i).1,(unmarked q s i).2.1⟩,
    fun q i => untouched q s i,fun q => initial_excess q s hs,
    fun q i => (unmarked q s i).2.2,positive_clock s (by linarith only [b]),
    same_clocks 5 s,b,sum_zero 5 s,fun i => ordinary 5 s i⟩

theorem exists_local_excess : ∃ s : ℝ, 0 < s ∧ Reading s :=
  ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and residual_clock_bias).exists

end Dent.Inference
