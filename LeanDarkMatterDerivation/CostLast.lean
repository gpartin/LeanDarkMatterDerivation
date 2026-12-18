/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CostData

noncomputable section
namespace Dent.WakeTest.Budget
open Dent.Ring.Return Dent.WakeTest.Memory

/- One kernel reduction per reading. The two signed clock bounds and
the energy include the complete 19-site sum for both launch conditions.
Serial elaboration limits peak memory for these large integer proofs. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 35000000

theorem exact2 :
    (36257 * normalizer d < 100 * price d two threeF ∧
      100 * price d two threeF < 36258 * normalizer d) ∧
    (568 * d < 1000 * floorN two ∧ 1000 * cap two < 619 * d) := by
  decide +kernel

theorem exact3 :
    (40958 * normalizer e < 100 * price e threeF four ∧
      100 * price e threeF four < 40959 * normalizer e) ∧
    (1192 * e < 1000 * floorN threeF ∧ 1000 * cap threeF < 1288 * e) := by
  decide +kernel

theorem exact4 :
    (73845 * normalizer f < 100 * price f four five ∧
      100 * price f four five < 73846 * normalizer f) ∧
    (2466 * f < 1000 * floorN four ∧ 1000 * cap four < 2662 * f) := by
  decide +kernel

end Dent.WakeTest.Budget
