/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReturnAxis

noncomputable section
namespace Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open G
def product (b : G) (i : Site) := (signalC b i).mul (signalU b i)
def tally (b : G) := ((product b far).bar.mul (product b near)).y
def factor : ℤ := 361^2*f^4
def diagonals (b : G) :=
  ((nearA b (nb near 6)).add (nearA b (nb near 7))).add
  ((nearA b (nb near 8)).add (nearA b (nb near 9)))

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem cuts :
    spring spin near = spring one near ∧
    probeCut spin near = probeCut one near ∧
    mixed spin near ≠ mixed one near ∧
    (mixed spin near).sub (mixed one near) = (diagonals one).sub (diagonals spin) ∧
    product spin far = product one far := by decide +kernel

/-- Integer inequalities, proved by the kernel with no floating-point conversion. -/
theorem orders :
    1635 * factor < -4 * tally spin * 10^9 ∧
    -4 * tally spin * 10^9 < 1636 * factor ∧
    163 * factor < 4 * (tally one - tally spin) * 10^23 ∧
    4 * (tally one - tally spin) * 10^23 < 164 * factor ∧
    (signalC one near).mag < (signalC spin near).mag := by decide +kernel

end Dent.Ring.Return
