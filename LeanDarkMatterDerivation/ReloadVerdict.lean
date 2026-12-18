/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReloadRelease
import LeanDarkMatterDerivation.ReloadGradient
import LeanDarkMatterDerivation.ReloadFlow
import LeanDarkMatterDerivation.ReloadMeter

noncomputable section
namespace Dent.Reload
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (EqualAt clip tick_eq inward)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.Ring.Return G

def loadedTotal (d) := ∑ j ∈ Finset.range 4, inward (past d true (j+2)) sensor

theorem continuous (d n) (hd : 7 ≤ d) (a : n ≤ 3) :
    inward (past d true (n+2)) sensor = readingAt d true n := by
  have same {r i} (h : r ≤ 2) (v : inside r i) :
      Compact.record (past d true (n+2)) i = Compact.record (scene d true n) i := by
    obtain ⟨p,u,c⟩ := link d n (by omega) v
    simp only [Compact.record,p,u,c]
  unfold readingAt inward
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · exact Compact.bond_same j (same (by decide) here) (same (by decide) (outer here j))
  · rfl

theorem actual_cost (d : ℕ) (hd : 7 ≤ d) {i} (a : inside 1 i) :
    nativeEnergy (fields (past d true 4)) (fields (past d true 5)) i =
    nativeEnergy (fields (scene d true 2)) (fields (scene d true 3)) i :=
  local_energy (link d 2 (by omega) a) (link d 3 (by omega) a)
    (fun j => link d 2 (by omega) (outer a j))

theorem clock_history (d n) (hd : 7 ≤ d) (a : n ≤ 3) :
    19*clock (past d true (n+2)) O = 19 - dent n := by
  have o : inside 0 O := fun i => by simp [O]
  have e : clock (past d true (n+2)) O = clock (scene d true n) O := by
    change Real.sqrt (density (cz _))/19 = Real.sqrt (density (cz _))/19
    rw [(link d n (by omega) o).2.2]
  rw [e,observe d true n (by omega) o,dent,sub_sub_cancel]
  rfl

attribute [local irreducible] total cost full loadedTotal dent past scene readingAt side projection
set_option maxHeartbeats 1200000
theorem not_calibrated (d) (hd : 7 ≤ d) :
    ∀ k : ℝ, 0 ≤ k → k * total d false < cost d false 0 := by
  intro k hk
  have a := (enough d (by omega)).1 false
  have b := mul_nonpos_of_nonneg_of_nonpos hk (net d (by omega)).1.le
  exact b.trans_lt (lt_of_lt_of_le (by norm_num) a)

/-- Two later readings cannot both exhibit an excess under the
weak static spatial conversion, even with positive probe transfer. -/
theorem no_joint (d) (hd : 7 ≤ d) :
    ¬ (∀ n, 2 ≤ n → n ≤ 3 → cost d true n < full true n ∧
          readingAt d false n < inward (past d true (n+2)) sensor) := by
  intro a
  exact (not_lt.mpr (undercount d hd).2.2.le) (a 2 le_rfl (by decide)).1

theorem verdict (d) (hd : 7 ≤ d) :
    Stage1.FreelyEvolves h (fun n => fields (past d true n)) ∧
    Stage1.FreelyEvolves h (fun n => fields (scene d false n)) ∧
    (∀ i n, n ≤ 1 → (scene d true n).p i = (scene d false n).p i ∧
      (scene d true n).u i = (scene d false n).u i) ∧
    0 < into (past d true 1) ∧ 0 < into (past d true 3) ∧
    0 < dent 0 ∧ dent 0 < dent 1 ∧ dent 1 < dent 2 ∧ dent 2 ≤ dent 3 ∧
    (∀ n, n ≤ 3 → 0 < side n 0 1 ∧ 0 < side n (-1) (-2) ∧ 0 < projection n) ∧
    total d false < 0 ∧ 0 < loadedTotal d ∧
    (∀ n, 2 ≤ n → n ≤ 3 → readingAt d false n < inward (past d true (n+2)) sensor) ∧
    full true 2 < 169 ∧ 220 ≤ cost d true 2 ∧ full true 2 < cost d true 2 := by
  have e : loadedTotal d = total d true := by
    unfold loadedTotal total
    refine Finset.sum_congr rfl ?_
    intro j hj
    have h := Finset.mem_range.mp hj
    exact continuous d j hd (by omega)
  obtain ⟨a,_,_,_,b,_⟩ := reload d hd
  obtain ⟨l,_,f,_,g,t⟩ := deepens
  obtain ⟨p,q,r⟩ := net d (by omega)
  refine ⟨(law_free d true).1,(law_free d false).2,same_material d,
    a,b,by linarith only [l],by linarith only [f],g,t,exterior,p,by rw [e];exact q,?_,undercount d hd⟩
  intro n x y
  rw [continuous d n hd y]
  exact r n x y

end Dent.Reload
