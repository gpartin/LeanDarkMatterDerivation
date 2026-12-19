/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ClockTolerance
import LeanDarkMatterDerivation.DynamicVerdict
import LeanDarkMatterDerivation.ReturnPath
import LeanDarkMatterDerivation.CompactEdge

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate

/-- The precise positive result and the cost on the very same freely evolved history.
This concerns the Ψ phase current and a site with no local Ψ load, not an empty halo. -/
theorem passage_and_cost :
    ∃ q : ℕ → Slice, Passage q ∧ load (q 2) (q 3) O = 0 ∧
      (∀ d : C19Neighbor, d ≠ 0 → 7 < ‖(q 2).p (nb O d)‖) ∧
      energy (q 1) (q 2) O < 375 ∧ 678 < links (q 2) O ∧ 678 < energy (q 2) (q 3) O ∧
      0 < reading (q 3) O ^ 2 ∧ reading (q 3) O ^ 2 < reading (q 2) O ^ 2 ∧
        reading (q 2) O ^ 2 < reading vac O ^ 2 := by
  let q := packet (launch launchBias)
  have hp : Passage q := common _ (shaped _)
  have eq : (q 3).p O = 0 := by simpa only [q,packet,run,after,released] using empty_twice
  have hz : load (q 2) (q 3) O = 0 := by simp [load,hp.empty,eq,wt]
  have he := clearance_increases_energy _ (shaped launchBias) hz
  exact ⟨q,hp,hz,occupied_shell,he.1,he.2.1,he.2.2,local_contrast _ hp⟩

end Dent
