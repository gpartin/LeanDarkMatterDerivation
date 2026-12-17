/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingMasks

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


variable (a b : ℂ)
def second := runRing a b 2

theorem expansions (i : Site) :
    (second a b).p i =
      carrier a b i - ((wt (carrier a b i) + wt (sensor i) : ℝ):ℂ)/361*carrier a b i -
      2/361*lap (carrier a b) i ∧
    (second a b).u i =
      (1+I)*sensor i - ((wt (carrier a b i) + wt (sensor i) : ℝ):ℂ)/361*sensor i -
      2/361*lap sensor i ∧
    (second a b).c i = 19 - ((wt (carrier a b i)+wt (sensor i):ℝ):ℂ)/19 -
      2/6859*(star (carrier a b i)*lap (carrier a b) i + star (sensor i)*lap sensor i) := by
  have l : lap (fun _ => 19) i = 0 := by simp [lap,scalarC19Laplacian]
  change (tick first (startRing a b)).p i = _ ∧ (tick first (startRing a b)).u i = _ ∧
    (tick first (startRing a b)).c i = _
  have ar (f : Field) : lap (area ⟨f,fun _ => 19⟩) i = 19*lap f i := lap_scale f 19 i
  simp only [tick,left,right,reaction,ap,ac,row,probe,first,startRing,l,
    ar,show wt 19 = 361 by norm_num [wt,Complex.normSq_apply],h]
  push_cast
  norm_num [Complex.star_def]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem response (m : ℝ) (ha : wt a = m) (hb : wt b = m) (i) :
    (second a b).u i = U i ∧ (second a b).c i = C m i := by
  rw [(expansions a b i).2.1,(expansions a b i).2.2,lap_sensor]
  by_cases z : onRing i
  · obtain ⟨j,_,w,r⟩ := ring_data a b m ha hb i z
    have v := (empty i (distinct z)).1
    have y : star (carrier a b i) * (24 * carrier a b i) = 24*(m:ℂ) := by
      rw [mul_left_comm,Sheets.sq,w]
    simp only [C,U,dent,j,r,y,v,w,star_zero,show wt 0 = 0 by simp [wt]]
    push_cast
    constructor <;> ring
  rw [absent a b i z]
  by_cases l : loaded i
  · obtain ⟨v,_,w,_,_⟩ := placed i l
    norm_num [C,U,alpha,gap,uncovered i z,v,w,wt,Complex.star_def]
    ring
  · norm_num [C,U,uncovered i z,(empty i l).1,wt]

theorem ring_value (m : ℝ) (ha : wt a = m) (hb : wt b = m) (i) (hi : onRing i) :
    (second a b).p i = ((313:ℂ)-m)/361*carrier a b i ∧
    (second a b).c i = 19-dent m := by
  obtain ⟨j,_,w,r⟩ := ring_data a b m ha hb i hi
  rw [(expansions a b i).1,(response a b m ha hb i).2]
  norm_num [C,(empty i (distinct hi)).1,r,j,w,show wt 0 = 0 by simp [wt]]
  ring

theorem interference : (second a b).p corner = 4/361*(a+b) := by
  have u : ¬ onRing corner := by unfold onRing;decide
  rw [(expansions a b corner).1,absent _ _ _ u,lap_carrier,spatial.2.2.2.1,spatial.2.2.2.2]
  push_cast
  ring

end Dent.Ring
