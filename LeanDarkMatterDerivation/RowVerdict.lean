/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowMatch

import LeanDarkMatterDerivation.RowCost

noncomputable section
namespace Dent.Rows
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (Pattern standing travel EqualAt clip tick_eq record inward bond_same)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

open Dent.Ring.Return G

theorem source_flow (d : ℕ) (hd : 7 ≤ d) :
    (∀ n, 1 ≤ n → n ≤ 2 → 0 < outflux h (row (run d moving true n)) O 5) ∧
    (∀ n, 1+n ≤ d → outflux h (row (run d still true n)) O 5 = 0) := by
  refine ⟨?_,fun n a => (current d n a).2⟩
  intro n l u
  rw [(current d n (by omega)).1]
  apply mul_pos (by norm_num [h])
  interval_cases n
  · norm_num [amp,track,bands,start,Compact.spot,wt,Complex.normSq_apply]
  · let q := atN true 0 1
    have a := at_ok km true 1
    have b : ((q.a 0).mul (q.p 0)).val = (base 1:ℂ)^2*amp 2 := by
      unfold q
      rw [times,a.a 0,a.p 0,amp,track,moving]
      ring
    have t : 0 < (((q.a 0).mul (q.p 0)).mag:ℝ) := by
      exact_mod_cast signal.2.2.2.2
    rw [← Int.cast_pow] at b
    rw [WakeTest.Budget.norm_enc b] at t
    exact pos_of_mul_pos_right t (sq_nonneg _)

theorem isolated (d e n) {r i} (b : r+n ≤ d) (a : inside r i) :
    let v := run d e true n
    (wt (v.p i):ℂ)*v.u i = 0 ∧ right v i = ap (probe v) i :=
  (separate d e old (start true) n b a).2.2

theorem axis_clear (d e n) (b : 1+n ≤ d) :
    (run d e true n).p sensor = 0 :=
  (separate d e old (start true) n b here).1 rfl

attribute [local irreducible] meter signed factor base

theorem early (d : ℕ) (hd : 7 ≤ d) :
    meter d moving true 1 = 0 ∧ meter d moving true 2 = 0 ∧
    meter d evenMode true 1 = 0 ∧ meter d evenMode true 2 = 0 := by
  have z {e : Mode} {k : ℤ} {n : ℕ} (eq : e.k = k) (b : 2+(n+1) ≤ d)
      (a : signed true k n = 0) : meter d e true (n+1) = 0 := by
    have g := scaled eq d true n b
    rw [a,Int.cast_zero,mul_zero] at g
    exact (mul_eq_zero.mp g).resolve_left (pos n).ne'
  obtain ⟨a,b,c,g⟩ := start_zero
  exact ⟨z km (by omega) a,z km (by omega) b,z kf (by omega) c,z kf (by omega) g⟩

def net (d e) := ∑ n ∈ Finset.Icc 1 5, meter d e true n

theorem cumulative (d : ℕ) (hd : 7 ≤ d) :
    0 < net d evenMode ∧ net d evenMode < net d moving ∧ net d moving = net d still := by
  have vals (e) : net d e =
      meter d e true 1 + meter d e true 2 + meter d e true 3 + meter d e true 4 +
      meter d e true 5 := by
    rw [net,show Finset.Icc 1 5 = ({1,2,3,4,5}:Finset ℕ) by decide]
    simp;ring
  have q := bracket d 3 hd (by decide) (by decide)
  have r := bracket d 4 hd (by decide) (by decide)
  have t := bracket d 5 hd (by decide) (by decide)
  obtain ⟨a,b,c,g⟩ := early d hd
  refine ⟨?_,?_,?_⟩
  · rw [vals,c,g]
    linarith only [q.2.1,r.2.1,t.2.1]
  · rw [vals,vals,a,b,c,g]
    linarith only [q.2.1,r.2.1,t.2.1,q.2.2.1,r.2.2.1,t.2.2.1]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hn
    exact matched_meter d n (by omega)

theorem verdict (d : ℕ) (hd : 7 ≤ d) :
    (∀ e s, Stage1.FreelyEvolves h (fun n => fields (run d e s n))) ∧
    (∀ e n, 1+n ≤ d → (run d e true n).p sensor = 0) ∧
    (∀ e i, nativeEnergy (fields (run d moving true 0)) (fields (run d moving true 1)) i =
      nativeEnergy (fields (run d e true 0)) (fields (run d e true 1)) i) ∧
    clock (run d moving true 3) sensor ^ 2 < clock (run d moving false 3) sensor ^ 2 ∧
    0 < net d evenMode ∧ net d evenMode < net d moving ∧ net d moving = net d still := by
  have q := delay d hd
  exact ⟨fun e s => by unfold run;exact law d e old (start s),axis_clear d,same_energy d moving,
    q.2.1.trans q.2.2,cumulative d hd⟩

/-- A material observer using only this probe, χ and local source
intensity cannot separate the two histories in the protected region. -/
theorem observation (d n) {r i} (b : r+n ≤ d) (a : inside r i) :
    record (run d moving true n) i = record (run d still true n) i := by
  unfold run
  exact common d moving still rfl old (start true) n b a

theorem matched_window (d n) {r i} (b : r+1+n ≤ d) (a : inside r i) :
    (wt ((run d moving true n).p i):ℂ)*(run d moving true n).u i = 0 ∧
    record (run d moving true n) i = record (run d still true n) i ∧
    nativeEnergy (fields (run d moving true n)) (fields (run d moving true (n+1))) i =
      nativeEnergy (fields (run d still true n)) (fields (run d still true (n+1))) i ∧
    inward (run d moving true n) i = inward (run d still true n) i :=
  ⟨(isolated d moving n (by omega) a).1,observation d n (by omega) a,
    ongoing d n b a,all_cuts d n b a⟩

end Dent.Rows
