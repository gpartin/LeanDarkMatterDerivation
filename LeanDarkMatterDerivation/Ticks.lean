/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Receiver

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Signed area of two successive material samples. A positive value excludes
a stopped oscillator, a collinear flip and a vanishing sample. -/
theorem tick_conservation (x y : Slice) (i : Dent.Site) :
    charge y (advance x y) i = charge x y i := by
  simp only [charge,advance,Complex.mul_im,Complex.mul_re,Complex.sub_im,Complex.add_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,pow_two,
    Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem turn_eq (q s i n) :
    charge (path q s n) (path q s (n+1)) i = charge (hit q s) (after q s) i := by
  have e (k) : path q s (k+2) = advance (path q s k) (path q s (k+1)) := by
    rw [path,stream]
  induction n with
  | zero =>
    have k := tick_conservation (pre q s) (hit q s) i
    rw [← show path q s 2 = advance (pre q s) (hit q s) by rfl,release] at k
    exact k.symm
  | succ n ih => rw [e,tick_conservation,ih]

theorem handed (q s i n) :
    charge (path q s n) (path q s (n+1)) i =
      bath * wave.im * (1 + mark i s - q * a * mark i s) := by
  rw [turn_eq,← p2]
  simp [charge,hit,after,boost,Complex.mul_re,Complex.mul_im,show wave.re = a by rfl]
  ring

theorem ticking {s : ℝ} (hs : 0 < s) (small : s < 1/10) {q : ℝ} (sign : q = 5 ∨ q = -5)
    (i : Dent.Site) (n : ℕ) : 0 < charge (path q s n) (path q s (n+1)) i := by
  have phase : 0 < wave.im := by
    change 0 < h*Real.sqrt (V2.centeredPhaseRateSq h f)
    exact mul_pos (by unfold h; norm_num) (Real.sqrt_pos.2 background_interior.2.2.2)
  have band : 0 < a ∧ a < 1 := by
    norm_num [a,h,f,r,bath,Stage2.slope,w]
  rw [handed]
  apply mul_pos (mul_pos background_interior.1 phase)
  have p := mul_pos hs band.1
  have b := mul_lt_of_lt_one_right hs band.2
  unfold mark
  split
  · rcases sign with rfl|rfl <;> linarith
  · norm_num

/-- A trigger obtainable from the same pair of Psi samples. It identifies the
perturbed site within the prepared window, without a site label in the trigger. -/
def triggered (t : Trace) := 1 < wt t.middle

theorem middle_power (q s i) :
    wt (sensor (path q s) 0 i).middle = wt ((hit q s).p i) / bath := by
  change wt ((hit q s).p i / (path q s 2).p i) = _
  rw [wt,map_div₀,← wt,← wt,second_population]

theorem identifies (q s : ℝ) (hs : 0 < s) (i : Dent.Site) :
    triggered (sensor (path q s) 0 i) ↔ i = O := by
  rw [triggered,middle_power,lt_div_iff₀ background_interior.1,one_mul]
  have rest (j) : wt ((hit q 0).p j) = bath := by
    simp [hit,mark,boost_norm]
  by_cases e : i = O
  · subst i
    have u : wt ((hit q 0).p O) < wt ((hit q s).p O) := initial_excess q s hs
    rw [rest] at u
    exact iff_of_true u rfl
  · have z : (hit q s).p i = (hit q 0).p i := (untouched q s i e).2
    rw [z,rest]
    simp [e]

/-- Clock reconstruction loses phase information which the local record retains. -/
theorem distinguish (s : ℝ) (hs : 0 < s) :
    (sensor (path 5 s) 0 O).middle ≠ (sensor (path (-5) s) 0 O).middle := by
  have eq (q) : (sensor (path q s) 0 O).middle * wave = boost q s := by
    change ((hit q s).p O / (path q s 2).p O) * wave = _
    rw [release]
    simp only [hit,mark,ite_true,after]
    have p := (Real.sqrt_pos.2 background_interior.1).ne'
    have w : wave ≠ 0 := by intro e; have := wp; simp [wt,e] at this
    rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (show P ≠ 0 from p)),div_mul_cancel₀ _ w]
  intro same
  have m := eq 5
  rw [same,eq] at m
  have g := congrArg Complex.im m
  change wave.im * -5 * s = wave.im * 5 * s at g
  have v : 0 < wave.im := mul_pos (show 0 < h by unfold h; norm_num)
    (Real.sqrt_pos.2 background_interior.2.2.2)
  linarith only [mul_pos v hs,g]

end Dent.Inference
