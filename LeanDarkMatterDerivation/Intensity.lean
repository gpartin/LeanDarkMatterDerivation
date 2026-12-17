/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.VersionOne

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Local scalar observations of the material field. The last two entries are
squared increments, proportional to the two consecutive kinetic readings. -/
structure Pulses where
  past : ℝ
  present : ℝ
  future : ℝ
  left : ℝ
  right : ℝ

def pulses (a b c : ℂ) : Pulses := ⟨wt a, wt b, wt c, wt (b-a), wt (c-b)⟩

/-- Absolute native intensity units. No supplied reference population or phase. -/
def clockFrom (m : Pulses) : ℝ :=
  Real.sqrt (2 - ((m.past + m.present - m.left) / (2*m.present) +
    (m.future + m.present - m.right) / (2*m.present)) - h^2*m.present)

theorem component (a b : ℂ) :
    (wt a + wt b - wt (a-b)) / (2*wt b) = (a/b).re := by
  rw [Complex.div_re]
  simp only [wt,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  rw [show a.re*a.re+a.im*a.im+(b.re*b.re+b.im*b.im)-
      ((a.re-b.re)*(a.re-b.re)+(a.im-b.im)*(a.im-b.im)) =
      2*(a.re*b.re+a.im*b.im) by ring, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), add_div]

/-- Works on arbitrary adjacent layers of the aligned sector whenever the
middle sample is live. It does not require a return to the background. -/
theorem scalar_read (x y : Slice) (i : Dent.Site) (p : y.p i ≠ 0) :
    clockFrom (pulses (x.p i) (y.p i) ((advance x y).p i)) =
      V37CycleClockLoad.clock (state y) i := by
  have symm : wt (y.p i - x.p i) = wt (x.p i - y.p i) := by
    rw [← neg_sub (x.p i) (y.p i),wt,Complex.normSq_neg]; rfl
  simp only [clockFrom,pulses,symm,component,← Complex.add_re,turn x y i p]
  rw [← clock_sq]
  congr 1
  ring

def localClock (y : ℕ → Slice) (n : ℕ) (i : Dent.Site) : ℝ :=
  clockFrom (pulses ((y n).p i) ((y (n+1)).p i) ((y (n+2)).p i))

def source (y : ℕ → Slice) (i : Dent.Site) :=
  48*D*(1 - localClock y 1 i / localClock y 0 i)

theorem scalar_history (q s : ℝ) (m : MaterialReadout s) (hq : q = 5 ∨ q = -5)
    (i : Dent.Site) (n : ℕ) :
    localClock (path q s) n i = V37CycleClockLoad.clock (state (path q s (n+1))) i := by
  have p : (path q s (n+1)).p i ≠ 0 := by
    intro e
    have k := m.turns q hq i n
    simp [charge,e] at k
  unfold localClock
  rw [show path q s (n+2) = advance (path q s n) (path q s (n+1)) by rw [path,stream]]
  exact scalar_read _ _ _ p

theorem scalar_estimate (q s : ℝ) (hs : 0 < s) (m : MaterialReadout s)
    (hq : q = 5 ∨ q = -5) :
    source (path q s) O = report (input (path q s) O) := by
  rw [source,scalar_history q s m hq,scalar_history q s m hq]
  change _ = localEstimate (sensor (path q s) 0 O)
  rw [localEstimate,localDrop,sensor_pair q s hs.le]

attribute [local irreducible] path source report input excess

/-- The same bias is observable with local scalar data alone. -/
theorem scalar_witness :
    ∃ s : ℝ, 0 < s ∧ MaterialReadout s ∧
      0 < excess 5 s ∧ 2*excess 5 s < source (path 5 s) O ∧
      source (path 5 s) O = source (path (-5) s) O ∧
      source (path (-5) s) O < excess (-5) s := by
  obtain ⟨s,p,m,_⟩ := material_clock_inference
  have a := scalar_estimate 5 s p m (.inl rfl)
  have b := scalar_estimate (-5) s p m (.inr rfl)
  exact ⟨s,p,m,m.dynamics.bias.1,lt_of_lt_of_eq m.overestimate a.symm,
    a.trans (m.equalEstimate.trans b.symm),lt_of_eq_of_lt b m.underestimate⟩

end Dent.Inference
