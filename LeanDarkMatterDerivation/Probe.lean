/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Volume

noncomputable section
namespace Dent.Spatial
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

def station : Site := ![4,0,0]
def mark (n : ℕ) (t : ℝ) := (mode n t).p station
def reference (t : ℝ) := wt (mark 6 t)
def unit (s : ℕ → Slice) := wt ((s 6).p station)
def turn (s : ℕ → Slice) (k : ℕ) := star ((s 6).p station) * (s k).p station

/-- A pair of successive phase records relative to the first record.
No interpolation or assumption of equal physical tick durations. -/
def twoMarks (s : ℕ → Slice) : Prop :=
  0 < unit s ∧
  charge (s 1) (s 2) station < charge (s 6) (s 7) station ∧
  10 * |(turn s 7).re| < (turn s 7).im ∧
  0 < (turn s 8).im ∧ (turn s 8).re < -(turn s 8).im / 2 ∧
  0 < charge (s 7) (s 8) station

theorem mark_at {n r a} (h : holds (mode n 0) n r a) (e : 4 ≤ r) :
    mark n 0 = ⟨line a.u station,line a.v station⟩ := by
  have l : inside 4 station := by decide
  obtain ⟨u,v,_⟩ := h _ (inc l e)
  exact Complex.ext u v

theorem reference_at : reference 0 = 361^12 := by
  rw [reference,mark_at m6 (by decide)]
  norm_num [line,idx,station,fold8,a6,wt,Complex.normSq_apply]

theorem ctrl (n i) : Continuous (fun t => (mode n t).p i) :=
  (continuous_solution _ _ n i).1
theorem run_mark (n) : Continuous (mark n) := ctrl n _
theorem ref_cont : Continuous reference := cont_wt.comp (run_mark 6)

def pair (n m : ℕ) (t : ℝ) := star (mark n t) * mark m t
theorem pc (n m) : Continuous (pair n m) := (run_mark n).star.mul (run_mark m)
theorem register (t : ℝ) : unit (path t) = t^2 * reference t := wt_scale t _
theorem transfer (t : ℝ) (n m : ℕ) :
    star ((path t n).p station) * (path t m).p station = ((t^2:ℝ):ℂ) * pair n m t := by
  simp [path,encode,pair,mark]; ring

theorem positive_marks :
    (pair 1 2 0).im < (pair 6 7 0).im ∧
    10 * |(pair 6 7 0).re| < (pair 6 7 0).im ∧
    0 < (pair 6 8 0).im ∧ (pair 6 8 0).re < -(pair 6 8 0).im / 2 ∧
    0 < (pair 7 8 0).im := by
  simp only [pair,mark_at m1 (by decide),mark_at m2 (by decide),mark_at m6 (by decide),
    mark_at m7 (by decide),mark_at m8 (by decide)]
  norm_num [line,idx,station,fold8,a1,a2,a6,a7,a8,Complex.mul_re,Complex.mul_im]

attribute [local irreducible] mode path mark reference pair
theorem phase_window : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → twoMarks (path t) := by
  have e := positive_marks
  have pr (n m) : Continuous (fun t => (pair n m t).re) := Complex.continuous_re.comp (pc n m)
  have pi (n m) : Continuous (fun t => (pair n m t).im) := Complex.continuous_im.comp (pc n m)
  have rr : 0 < reference 0 := by rw [reference_at]; norm_num
  filter_upwards [opens ref_cont rr, rising (pi 1 2) (pi 6 7) e.1,
    rising ((pr 6 7).abs.const_mul 10) (pi 6 7) e.2.1,opens (pi 6 8) e.2.2.1,
    rising (pr 6 8) ((pi 6 8).neg.div_const 2) e.2.2.2.1,
    opens (pi 7 8) e.2.2.2.2] with t a b c d f g ht
  have p := sq_pos_of_pos ht
  simp only [twoMarks,register,charge,turn,transfer,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,abs_mul,abs_of_pos p]
  refine ⟨mul_pos p a,mul_lt_mul_of_pos_left b p,?_,mul_pos p d,?_,mul_pos p g⟩
  · rw [mul_left_comm]; exact mul_lt_mul_of_pos_left c p
  · rw [← mul_neg,mul_div_assoc]
    exact mul_lt_mul_of_pos_left f p

end Dent.Spatial
