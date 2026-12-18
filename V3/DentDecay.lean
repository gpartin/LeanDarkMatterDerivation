import DentGain
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

open Filter Topology

theorem fade : Tendsto attenuation atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one boundsRatio.1.le boundsRatio.2

def envelope (a : Probe) (d t : ℝ) :=
  -(3*(t*(a.amp^2+d^2)-38*d)^5/19^8)

theorem scaleFactor (a : Probe) (d : ℝ) (n : ℕ) :
    scaledRate a d n = (stepRatio^5)^n * envelope a d (attenuation n) := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  change scaledRate a d n = attenuation n ^ 5 * _
  unfold scaledRate rate envelope
  have h : (attenuation n * a.amp)^2 + (19-attenuation n*d)^2 - 361 =
      attenuation n * (attenuation n*(a.amp^2+d^2) - 38*d) := by ring
  rw [h,mul_pow]; ring

theorem summableRate (a : Probe) (d : ℝ) : Summable (scaledRate a d) := by
  have h : Continuous (envelope a d) := by unfold envelope; fun_prop
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Set.Icc (0:ℝ) 1) h.continuousOn
  have g : Summable (fun n : ℕ => (stepRatio^5)^n) :=
    summable_geometric_of_lt_one (by norm_num [stepRatio]) (by norm_num [stepRatio])
  apply Summable.of_norm_bounded (g.mul_right B)
  intro n
  rw [scaleFactor,norm_mul,Real.norm_of_nonneg (show 0 ≤ (stepRatio^5)^n by
    unfold stepRatio; positivity)]
  exact mul_le_mul_of_nonneg_left (hB _ ⟨(rangeWeight n).1.le,(rangeWeight n).2⟩)
    (by unfold stepRatio; positivity)

theorem memoryLimit (a : Probe) :
    Tendsto (memory a) atTop (𝓝 (∑' n, incrementAt a n)) := by
  have g : Summable (incrementAt a) :=
    ((summableRate a depthDrop).sub (summableRate a (baseDrop a))).mul_left _
  exact g.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

end DentOptics
