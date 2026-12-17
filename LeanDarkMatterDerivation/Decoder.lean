/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Kick

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open V37WeakSourceBalance
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Use the finite C19 inverse before making a continuum interpretation. -/
def decode (d : Dent.Site → ℝ) (i : Dent.Site) := 12*D*FlatClock.L d i

theorem calibrated (u : Dent.Site → ℝ) (hu : BoundedProfile u) (decay : Tendsto u cofinite (𝓝 0))
    (n : ℕ) (i : Dent.Site) :
    decode (fun j => deriv (fun s => bodyDent u s n j) 0) i =
      deriv (fun s => nativeEnergy (bodyHistory u s n) (bodyHistory u s (n+1)) i) 0 := by
  have e := measured_body u hu decay n
  simp only [decode,(e.1 _).deriv,(e.2 _).deriv,FlatClock.L,radialLaplacian,
    Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem point_calibration (n : ℕ) :
    (∀ i, decode (fun j => deriv (fun s => relativeDent s n j) 0) i =
      deriv (fun s => nativeEnergy (history s n) (history s (n+1)) i) 0) ∧
    Tendsto (fun i => latticeRadius i * deriv (fun s => relativeDent s n i) 0)
      cofinite (𝓝 ((12*D/χref)/(4*Real.pi*(12*D)))) := by
  obtain ⟨x,y,z⟩ := measured_point_response n
  refine ⟨fun i => ?_,z⟩
  simp only [(x _).deriv,(y _).deriv]
  have l : FlatClock.L (fun j => c19SliceKernel j/χref) i = FlatClock.L c19SliceKernel i/χref := by
    unfold FlatClock.L radialLaplacian
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [decode,l,show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i]
  split <;> ring

def observed (q s : ℝ) (i : Dent.Site) :=
  1 - V37CycleClockLoad.clock (state (path q s 2)) i / (χref/19)

def ratio (x : ℝ) := 1-2*b*x+x^2

theorem norm_sub (z : ℂ) (hz : wt z = 1) (A B : ℝ) :
    wt ((A:ℂ)*z-B) = A^2-2*A*B*z.re+B^2 := by
  simp only [wt,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im] at hz ⊢
  linear_combination A^2*hz

theorem wc (x : ℝ) : wt ((r:ℂ)*(z-x)) = r^2*ratio x := by
  have e := norm_sub z wz 1 x
  rw [Complex.ofReal_one,one_mul] at e
  rw [wt,Complex.normSq_mul,Complex.normSq_ofReal,← wt,e,show z.re = b by rfl,ratio]; ring

theorem read (q s i) : observed q s i = 1-Real.sqrt (ratio (shift q (mark i s))) := by
  unfold observed
  rw [release]
  change 1-Real.sqrt (density (cz _))/19/(χref/19) = _
  rw [den_c,show (after q s).c i = (r:ℂ)*(z-shift q (mark i s)) by rfl,wc,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq (by unfold r; norm_num)]
  unfold r; ring

theorem shift0 (q) : shift q 0 = 0 := by unfold shift; ring

theorem ordinary (q s i) (e : i ≠ O) : observed q s i = 0 := by
  simp [read,mark,e,shift0,ratio]

theorem central (q s) :
    decode (observed q s) O = 48*D*(1-Real.sqrt (ratio (shift q s))) := by
  have step (d) : observed q s (nb O d) = 0 := ordinary _ _ _ (face0 d)
  unfold decode FlatClock.L radialLaplacian
  simp only [← show nb = infiniteGeometry.neighbor from rfl,step,sub_zero,normalizedWeight,
    ← Finset.sum_mul,← Finset.sum_div,total_weight]
  rw [read,show mark O s = s by simp [mark]]
  ring

end Dent.Inference
