/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Signs
import LeanDarkMatterDerivation.Ledger

noncomputable section
namespace Dent.Late
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter

def shift (n : ℕ) (i : Site) (t : ℝ) := -((q n t).c i).re

theorem radial_scale (n : ℕ) (i : Site) (t : ℝ) :
    19 - ((story t n).c i).re = t^2 * shift n i t := by
  simp [story,encode,radius,pow_two,Complex.mul_re,Complex.mul_im,shift]

theorem share_zero {i : Site} (hi : central i) :
    3/100 * shift 4 i 0 < direct 0 3 i ∧ direct 0 3 i < 4/100 * shift 4 i 0 ∧
    8/1000 * shift 5 i 0 < direct 0 4 i ∧ direct 0 4 i < 9/1000 * shift 5 i 0 := by
  simp only [direct,impulse,Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.reduceAdd,reduced,radius,shift,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 8 ≠ 0), zero_mul,add_zero,
    (first i (inc hi.1 (by decide))).1,(hit2 i (inc hi.1 (by decide))).1,
    (hit3 i (inc hi.1 (by decide))).1,(hit4 i (inc hi.1 (by decide))).1,
    (hit4 i (inc hi.1 (by decide))).2,(hit5 i (inc hi.1 (by decide))).2,center hi]
  norm_num [h,wt,Complex.normSq_apply,p1,p2,p3,p4,d4,d5]

theorem rising {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (e : f 0 < g 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t < g t :=
  (hf.tendsto 0).eventually_lt (hg.tendsto 0) e

theorem shift_cont (n i) : Continuous (shift n i) := by
  have := (sc n i).2
  unfold shift
  fun_prop

def fraction (s : ℕ → Slice) (n : ℕ) (i : Site) (a b : ℝ) : Prop :=
  a*(19-((s (n+1)).c i).re) < residual s n i ∧ residual s n i < b*(19-((s (n+1)).c i).re)

theorem share {i : Site} {n : ℕ} {a b : ℝ}
    (lo : a*shift (n+1) i 0 < direct 0 n i) (hi : direct 0 n i < b*shift (n+1) i 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → fraction (story t) n i a b := by
  have dc : Continuous (fun t => direct t n i) := direct_cont n i
  filter_upwards [rising ((shift_cont _ _).const_mul a) dc lo,
    rising dc ((shift_cont _ _).const_mul b) hi] with t lt gt ht
  rw [fraction,projected,radial_scale,mul_left_comm a,mul_left_comm b]
  exact ⟨mul_lt_mul_of_pos_left lt (by positivity),mul_lt_mul_of_pos_left gt (by positivity)⟩

def toll (s : ℕ → Slice) (k : ℕ) (i : Site) :=
  load (s k) (s (k+1)) i + bonds (s k) i

def quiet (s : ℕ → Slice) (M : ℝ) (n : ℕ) (i : Site) : Prop :=
  M*toll s (n+1) i < deficit (s (n+1)) i ∧ M*toll s (n+1) i < residual s n i ∧
    M*toll s (n+1) i < charge (s 1) (s 2) i

theorem mscale (k : ℕ) (i : Site) (t : ℝ) :
    toll (story t) k i = t^2 * bill k i t :=
  scale_measure t (q k t) (q (k+1) t) i

theorem dominates {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a : f 0 = 0) (b : 0 < g 0) (M : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → M*(t^2*f t) < t^2*g t := by
  have e : M * f 0 < g 0 := by rw [a,mul_zero]; exact b
  filter_upwards [rising (hf.const_mul M) hg e] with t lt ht
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left lt (by positivity)

theorem deq (i n t) : deficit (story t n) i = t^2 * deficitCoeff n i t :=
  scale_deficit t (q n t) i
theorem geq (i t) : charge (story t 1) (story t 2) i = t^2*tag 1 i t :=
  scale_charge t (q 1 t) (q 2 t) i

attribute [local irreducible] story q tag deficitCoeff charge deficit bill direct residual toll
theorem small {i : Site} (hi : central i) (M : ℝ) {n : ℕ} (hn : 0 < n)
    (zero : bill (n+1) i 0 = 0) (hd : 0 < deficitCoeff (n+1) i 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → quiet (story t) M n i := by
  have bc := cb (n+1) i
  have a := dominates bc (cd (n+1) i) zero hd M
  have b := dominates bc (direct_cont n i) zero (direct_pos n hn i (loaded hi).1) M
  have c := dominates bc (ct 1 i) zero (loaded hi).2.1 M
  filter_upwards [a,b,c] with t ha hb hc ht
  simp only [quiet,mscale,projected,deq,geq]
  exact ⟨ha ht,hb ht,hc ht⟩

end Dent.Late
