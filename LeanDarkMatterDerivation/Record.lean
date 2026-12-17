/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Bands
import LeanDarkMatterDerivation.Probe
import LeanDarkMatterDerivation.Silence

noncomputable section
namespace Dent.Spatial
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

def sample (s : ℕ → Slice) (n : ℕ) (i : Site) :=
  1000000 * deficit (s n) i / unit s

theorem readout (s : ℕ → Slice) (n : ℕ) (i : Site) :
    sample s n i = 1000000*361*(reading vac i ^ 2 - reading (s n) i ^ 2) / unit s := by
  have w : wt (vac.c i) = 361 := by norm_num [vac,wt,Complex.normSq_apply]
  rw [sample,reading_sq,reading_sq,w,deficit]
  ring

def measured (s : ℕ → Slice) (M : ℝ) (n : ℕ) (i : Site) : Prop :=
  (bottom n (rank i) : ℝ) < sample s n i ∧ sample s n i < top n (rank i) ∧
  M * toll s n i < deficit (s n) i ∧ M * toll s n i < charge (s 1) (s 2) i

def escaped (s : ℕ → Slice) (i : Site) : Prop :=
  0 < charge (s 1) (s 2) i ∧ charge (s 1) (s 2) i / 2 < ∑ d, outflux h (s 2) i d ∧
    0 < deficit (s 3) i

theorem ms (n) : Smooth (mode n) := continuous_solution _ _ n
theorem q_cont (n i) : Continuous (Q n i) := by
  have a := ctrl n i
  have b := ctrl (n+1) i
  unfold Q charge
  fun_prop

theorem gain_cont (n i) : Continuous (gain n i) := by
  have a := (ms n i).2
  unfold gain delta
  fun_prop

theorem fee_cont (n i) : Continuous (fee n i) := cont_costs (ms n) (ms _) i
theorem d_eq (n i t) : deficit (path t n) i = t^2 * gain n i t := scale_deficit t _ _
theorem f_eq (n i t) : toll (path t) n i = t^2 * fee n i t := scale_measure t _ _ _
theorem q_eq (n i t) : charge (path t n) (path t (n+1)) i = t^2 * Q n i t :=
  scale_charge t _ _ _
theorem q_one (i t) : charge (path t 1) (path t 2) i = t^2 * Q 1 i t := q_eq 1 i t
theorem flux_eq (i t) : ∑ d, outflux h (path t 2) i d = t^2 * Q 1 i t - t^2 * Q 2 i t := by
  have e := balance h (path t 1) (path t 2) i
  rw [← update t 1,q_eq 1,q_eq 2] at e
  exact e.symm

theorem order {a b : ℝ} (hb : 2*b < a) : b < a/2 := by linarith

theorem compare {a b g r t : ℝ} (ht : 0 < t) (hr : 0 < r)
    (l : a*r < 1000000*g) (u : 1000000*g < b*r) :
    a < 1000000*(t^2*g)/(t^2*r) ∧ 1000000*(t^2*g)/(t^2*r) < b := by
  have pos : 0 < t^2*r := by positivity
  rw [lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor
  · linarith only [mul_lt_mul_of_pos_left l (sq_pos_of_pos ht)]
  · linarith only [mul_lt_mul_of_pos_left u (sq_pos_of_pos ht)]

attribute [local irreducible] path mode Q gain fee deficit charge reference toll
theorem leaves {i} (hi : inside 1 i) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → escaped (path t) i := by
  have z := initial_flux hi
  have e := order z.2.1
  filter_upwards [opens (q_cont 1 i) z.1,rising (q_cont 2 i) ((q_cont 1 i).div_const 2) e,
    opens (gain_cont 3 i) z.2.2] with t a b c ht
  simp only [escaped,q_one,flux_eq,d_eq]
  have hp := sq_pos_of_pos ht
  refine ⟨mul_pos hp a,?_,mul_pos hp c⟩
  linarith only [mul_lt_mul_of_pos_left b hp]

theorem in_band {n i} (M : ℝ) (hi : inside 1 i)
    (hz : fee n i 0 = 0)
    (bounds : bottom n (rank i)*(361:ℝ)^12 < 1000000*gain n i 0 ∧
      1000000*gain n i 0 < top n (rank i)*(361:ℝ)^12) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → measured (path t) M n i := by
  have h0 : 0 < (bottom n (rank i):ℝ) := by unfold bottom; split <;> [skip;split] <;> push_cast <;> positivity
  have hg : 0 < gain n i 0 := by
    have pos := mul_pos h0 (by norm_num : (0:ℝ) < 361^12)
    linarith only [pos,bounds.1]
  rw [← reference_at] at bounds
  have f := fee_cont n i
  have g := gain_cont n i
  have lo := rising (ref_cont.const_mul (bottom n (rank i):ℝ)) (g.const_mul 1000000) bounds.1
  have up := rising (g.const_mul 1000000) (ref_cont.const_mul (top n (rank i):ℝ)) bounds.2
  have rr : 0 < reference 0 := by rw [reference_at]; norm_num
  filter_upwards [lo,up,opens ref_cont rr,dominates f g hz hg M,
    dominates f (q_cont 1 i) hz (initial_flux hi).1 M] with t l u r a b ht
  have p := compare ht r l u
  simp only [measured,sample,d_eq,f_eq,q_one,register]
  exact ⟨p.1,p.2,a ht,b ht⟩

end Dent.Spatial
