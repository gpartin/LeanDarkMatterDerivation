/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Duo

/-! Shared transverse quantities for the native energy and its material reconstruction.
The separation follows the review of LeanPool/lean-pool#1414 by Vasily Ilin. -/

noncomputable section
namespace Dent.Dynamic
open Dent.Sheets

/-- Total intensity of the two components of the material field. -/
def powerAt (y : Duo) (i : Site) := wt (y.p i) + wt (y.u i)

/-- The local well and coupling, evaluated on squared amplitudes. -/
def onsiteEnergy (substratePower materialPower : ℝ) : ℝ :=
  (substratePower - 361)^6 / (4 * 19^8) +
  substratePower * materialPower / 2 + materialPower^2 / 4

/-- Forward-interval kinetic energy of the two material components and live substrate. -/
def siteKinetic (x y : Duo) (i : Site) : ℝ :=
  (wt (y.p i - x.p i) + wt (y.u i - x.u i) + wt (y.c i - x.c i)) / (2 * h^2)

end Dent.Dynamic
