/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Coefficients
import LeanDarkMatterDerivation.Budget

noncomputable section
namespace Dent.Late
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter

def central (i : Site) : Prop := inside 2 i ∧ i 0 = 0
theorem center {i : Site} (hi : central i) : plane i = 0 := by simp [plane,hi.2,band]

theorem zero_cost {i : Site} (hi : central i) :
    costs 0 (q 4 0) (q 5 0) i = 0 ∧ costs 0 (q 5 0) (q 6 0) i = 0 := by
  have a : (q 4 0).p i = 0 := by rw [(hit4 i (inc hi.1 (by decide))).1,center hi]; rfl
  have b : (q 5 0).p i = 0 := by rw [(hit5 i (inc hi.1 (by decide))).1,center hi]; rfl
  have c : (q 6 0).p i = 0 := by
    rw [(hit6 i (inc hi.1 (by decide))).1,center hi]
    norm_num [C,p4,p5,L]
  have side (d : C19Neighbor) : (q 4 0).p (nb i d) = 0 ∧ (q 5 0).p (nb i d) = 0 := by
    rw [(hit4 _ (inc (outer hi.1 d) (by decide))).1,(hit5 _ (inc (outer hi.1 d) (by decide))).1]
    have hm := near_band (center hi) d
    generalize plane (nb i d) = j at *
    fin_cases j <;> first | contradiction | exact ⟨rfl,rfl⟩
  exact ⟨empty_costs a b (fun d => (side d).1),empty_costs b c (fun d => (side d).2)⟩

def deficitCoeff (n : ℕ) (i : Site) (t : ℝ) := -delta t ((q n t).c i)
def tag (n : ℕ) (i : Site) (t : ℝ) := charge (q n t) (q (n+1) t) i
def bill (n : ℕ) (i : Site) (t : ℝ) := costs t (q n t) (q (n+1) t) i

theorem loaded {i : Site} (hi : central i) : (q 1 0).p i ≠ 0 ∧
    0 < tag 1 i 0 ∧ tag 2 i 0 = 0 ∧ 0 < deficitCoeff 2 i 0 ∧
    0 < deficitCoeff 4 i 0 ∧ deficitCoeff 4 i 0 < deficitCoeff 5 i 0 := by
  simp only [tag,charge,deficitCoeff,(first i (inc hi.1 (by decide))).1,
    (hit2 i (inc hi.1 (by decide))).1,(hit2 i (inc hi.1 (by decide))).2,
    (hit3 i (inc hi.1 (by decide))).1,(hit4 i (inc hi.1 (by decide))).2,
    (hit5 i (inc hi.1 (by decide))).2,center hi]
  norm_num [delta,p1,p2,p3,d2,d4,d5,Complex.mul_im,Complex.ext_iff]

theorem arrived {i : Site} (hi : inside 2 i) (e : plane i = 2) :
    tag 1 i 0 + 1/1000 < tag 4 i 0 := by
  simp only [tag,charge,(first i (inc hi (by decide))).1,(hit2 i (inc hi (by decide))).1,
    (hit4 i (inc hi (by decide))).1,(hit5 i (inc hi (by decide))).1,e]
  norm_num [p1,p2,p4,p5,Complex.mul_im]

theorem sc (n) : Smooth (q n) := continuous_solution _ _ n
theorem ct (n i) : Continuous (tag n i) := by
  have a := (sc n i).1
  have b := (sc (n+1) i).1
  unfold tag charge
  fun_prop

theorem cd (n i) : Continuous (deficitCoeff n i) := by
  have a := (sc n i).2
  unfold deficitCoeff delta
  fun_prop

theorem cb (n i) : Continuous (bill n i) := cont_costs (sc n) (sc _) i

end Dent.Late
