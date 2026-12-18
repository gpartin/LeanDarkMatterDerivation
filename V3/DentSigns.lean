import DentCertificate
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

open Filter Topology

set_option maxHeartbeats 1200000 in
theorem arithmetic :
    accumulated (-5) 5 < 0 ∧ accumulated (-6) 6 < 0 ∧ 0 < accumulated (-7) 7 ∧
    signedCode (-5) 5 < 0 ∧ signedCode (-6) 6 < 0 ∧ signedCode (-7) 7 < 0 := by
  decide +kernel

theorem splitContinuous (p : ℤ) (n : ℕ) : Continuous (splitAt p n) :=
  (continuousAtSite _ _ _).sub (continuousAtSite _ _ _)

theorem runningContinuous (p : ℤ) (n : ℕ) : Continuous (running p n) :=
  continuous_finsetSum _ fun i _ => splitContinuous p i

def pattern (t : ℝ) :=
    running (-5) 5 t < 0 ∧ running (-6) 6 t < 0 ∧ 0 < running (-7) 7 t ∧
    splitAt (-5) 5 t < 0 ∧ splitAt (-6) 6 t < 0 ∧ splitAt (-7) 7 t < 0

attribute [local irreducible] signedCode accumulated running splitAt

theorem signBand : ∀ᶠ t in 𝓝 (0:ℝ), pattern t := by
  have f (k : ℕ) (hk : k ≤ 7) (u : accumulated (-(k:ℤ)) k < 0) :
      ∀ᶠ t in 𝓝 (0:ℝ), running (-(k:ℤ)) k t < 0 := by
    refine (runningContinuous (-(k:ℤ)) k).continuousAt.eventually (gt_mem_nhds ?_)
    apply neg_of_mul_neg_right _ (denomPos k).le
    rw [encodeRun k k hk le_rfl]; exact_mod_cast u
  have g (k : ℕ) (hk : k ≤ 7) (u : signedCode (-(k:ℤ)) k < 0) :
      ∀ᶠ t in 𝓝 (0:ℝ), splitAt (-(k:ℤ)) k t < 0 := by
    refine (splitContinuous (-(k:ℤ)) k).continuousAt.eventually (gt_mem_nhds ?_)
    apply neg_of_mul_neg_right _ (denomPos k).le
    rw [encodeSplit k k hk le_rfl]; exact_mod_cast u
  obtain ⟨a,b,c,d,e,j⟩ := arithmetic
  have h : ∀ᶠ t in 𝓝 (0:ℝ), 0 < running (-7) 7 t := by
    refine (runningContinuous (-7) 7).continuousAt.eventually (lt_mem_nhds ?_)
    apply pos_of_mul_pos_right _ (denomPos 7).le
    rw [show (-7:ℤ) = -(↑(7:ℕ):ℤ) by rfl,encodeRun 7 7 le_rfl le_rfl]
    exact_mod_cast c
  exact (f 5 (by decide) a).and ((f 6 (by decide) b).and (h.and
    ((g 5 (by decide) d).and ((g 6 (by decide) e).and (g 7 le_rfl j)))))

end Delay
end DentOptics
