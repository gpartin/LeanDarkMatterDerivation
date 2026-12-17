/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Lift
import LeanDarkMatterDerivation.Columns

noncomputable section
namespace Dent.Spatial
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

def supportBox : Finset Site := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-11:ℤ) 11)
def start (a : Col) : Slice :=
  ⟨fun i => if inside 11 i then ⟨line a.u i,line a.v i⟩ else 0, fun _ => 0⟩
def mode (n : ℕ) (t : ℝ) := solution (start a0) (start a1) t n
def path (t : ℝ) (n : ℕ) := encode t (mode n t)

theorem native_path (t) : Stage1.FreelyEvolves h (fun n => native (path t n)) := by
  simpa only [exact_solution,path,mode] using free h (encode t (start a0)) (encode t (start a1))

theorem update (t n) : path t (n+2) = step h (path t n) (path t (n+1)) := by
  simp only [path,mode,solution,commute]

theorem baseline (t) (i : Site) : (path t 0).c i = 19 ∧ (path t 1).c i = 19 := by
  simp [path,mode,solution,start,encode,radius]

theorem outside (t) {i : Site} (hi : i ∉ supportBox) :
    (path t 0).p i = 0 ∧ (path t 1).p i = 0 := by
  have e : ¬ inside 11 i := by
    intro h
    apply hi
    simp only [supportBox,Fintype.mem_piFinset,Finset.mem_Icc]
    intro a
    simpa using abs_le.mp (h a)
  simp [path,mode,solution,start,encode,e]

theorem begins {a : Col} (n : ℕ) (e : ∀ j k, a.f j k = 0) : holds (start a) n 11 a := by
  intro i hi
  simp [start,hi,pairs,e]

theorem less {s n r w m} (h : holds s n r w) (e : m ≤ r) :
    holds s n m w := fun i hi => h i (inc hi e)

theorem certify {n r x y z} (c : certificate n x y z)
    (u : holds (mode n 0) n r x) (v : holds (mode (n+1) 0) (n+1) (r+1) y) :
    holds (mode (n+2) 0) (n+2) r z := by
  have b := lift u v c.1 c.2.1 c.2.2
  simpa only [mode,solution] using b

theorem m0 : holds (mode 0 0) 0 11 a0 := by
  simpa only [mode,solution] using (begins (a := a0) 0 (by decide))
theorem m1 : holds (mode 1 0) 1 11 a1 := by
  simpa only [mode,solution] using (begins (a := a1) 1 (by decide))
theorem m2 : holds (mode 2 0) 2 10 a2 :=
  certify check2 (less m0 (by decide)) m1
theorem m3 : holds (mode 3 0) 3 9 a3 :=
  certify check3 (less m1 (by decide)) m2
theorem m4 : holds (mode 4 0) 4 8 a4 :=
  certify check4 (less m2 (by decide)) m3
theorem m5 : holds (mode 5 0) 5 7 a5 :=
  certify check5 (less m3 (by decide)) m4
theorem m6 : holds (mode 6 0) 6 6 a6 :=
  certify check6 (less m4 (by decide)) m5
theorem m7 : holds (mode 7 0) 7 5 a7 :=
  certify check7 (less m5 (by decide)) m6
theorem m8 : holds (mode 8 0) 8 4 a8 :=
  certify check8 (less m6 (by decide)) m7

def rank (i : Site) : ℕ := (idx i 0).val + (idx i 1).val + (idx i 2).val

theorem radial {i : Site} (hi : inside 1 i) :
    (rank i : ℤ) = i 0 ^ 2 + i 1 ^ 2 + i 2 ^ 2 := by
  have aux (a) : ((idx i a).val : ℤ) = i a ^ 2 := by
    have hx := abs_le.mp (hi a)
    have e : i a = -1 ∨ i a = 0 ∨ i a = 1 := by omega
    rcases e with e|e|e <;> norm_num [idx,fold8,e]
  simp [rank,aux]

theorem limit_idx {i : Site} (hi : inside 1 i) (a) : (idx i a).val ≤ 1 := by
  have hx := abs_le.mp (hi a)
  have e : i a = -1 ∨ i a = 0 ∨ i a = 1 := by omega
  rcases e with e|e|e <;> norm_num [idx,fold8,e]

theorem close_idx {i : Site} (hi : inside 2 i) (a) : (idx i a).val ≤ 2 := by
  have hx := abs_le.mp (hi a)
  have e : i a = -2 ∨ i a = -1 ∨ i a = 0 ∨ i a = 1 ∨ i a = 2 := by omega
  rcases e with e|e|e|e|e <;> norm_num [idx,fold8,e]

end Dent.Spatial
