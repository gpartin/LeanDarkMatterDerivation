import RegionalEnergy
noncomputable section
namespace DarkMatterReview
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open Dent Dent.Late Dent.Spatial
open Dent.Inference.Region (ball gather)
open DentOptics.Delay.Center Filter Topology

/-- Integer numerator of 722 times the quadratic energy coefficient.
The two terms count forward material velocity and outgoing area bonds. -/
def motion (a : Col) (i : Site) :=
  4 * (line (A a.u) i ^ 2 + line (A a.v) i ^ 2)

def edges (a : Col) (i : Site) : ℤ :=
  ∑ d : C19Neighbor, (if d.val < 6 then (2:ℤ) else 1) *
    (line a.u (nb i d) ^ 2 + line a.v (nb i d) ^ 2)

def numerator (a : Col) (i : Site) := motion a i + 361 * edges a i

def bill (a : Col) := numerator a Dent.O + ∑ d, numerator a (nb Dent.O d)

/-- Compute the needed forward velocity from the very next free step. -/
theorem forward {i : Site} (hi : inside 1 i) :
    361^2 * wt ((series 38 0).p i) = (motion w37 i:ℝ) := by
  have h37 (j : Site) (e : inside 2 j) := c37 j (inc e (by decide))
  have pr : (lap (series 37 0).p i).re = line (A w37.u) i := by
    have t := lift_lap hi (series 37 0).p (line w37.u) 1 Complex.reLm
      (fun j e => by rw [one_mul]; exact (h37 j e).1)
    rw [one_mul,line_lap] at t
    exact t
  have pi : (lap (series 37 0).p i).im = line (A w37.v) i := by
    have t := lift_lap hi (series 37 0).p (line w37.v) 1 Complex.imLm
      (fun j e => by rw [one_mul]; exact (h37 j e).2.1)
    rw [one_mul,line_lap] at t
    exact t
  obtain ⟨_,_,b,c⟩ := quietLayers hi
  have eq : series 38 0 = advance 0 (series 36 0) (series 37 0) := by
    simp only [series,solution]
  obtain ⟨x,y,_⟩ := scalar_step (series 36 0) (series 37 0) i
  rw [← eq,b,c,pr] at x
  rw [← eq,b,c,pi] at y
  simp only [Complex.zero_re,Complex.zero_im,sub_zero,mul_zero,zero_sub] at x y
  rw [wt,Complex.normSq_apply,← sq,← sq,mul_add,← mul_pow,← mul_pow,x,y,motion]
  push_cast
  ring

theorem edgeSum {i : Site} (hi : inside 1 i) :
    (∑ d, c19Weight d * wt ((series 37 0).p (nb i d))) = (edges w37 i:ℝ) := by
  rw [edges,Int.cast_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  obtain ⟨x,y,_⟩ := c37 _ (inc (outer hi d) (by decide))
  simp [wt,Complex.normSq_apply,x,y,c19Weight,sq]

theorem costNumerator {i : Site} (hi : inside 1 i) :
    722 * cost 0 (series 37 0) (series 38 0) i = (numerator w37 i:ℝ) := by
  rw [cost_zero _ _ _ (quietLayers hi).2.2.2,forward hi,edgeSum hi,numerator]
  push_cast
  rfl

theorem bill_eq : 722 * ledger 37 0 = (bill w37:ℝ) := by
  have o : inside 0 Dent.O := by simp [inside,Dent.O]
  rw [ledger,gather,mul_add,costNumerator (inc o (by decide)),Finset.mul_sum,bill,
    Int.cast_add,Int.cast_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => costNumerator (outer o j))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem comparisonCodes :
    0 < bill w37 ∧
    49034 * (361:ℤ)^37 * bill w37 < 722 * net w37 ∧
    722 * net w37 < 49035 * (361:ℤ)^37 * bill w37 := by
  simp only [bill,net,numerator,edges,C19Neighbor,Fin.sum_univ_succ]
  decide +kernel

end DarkMatterReview
