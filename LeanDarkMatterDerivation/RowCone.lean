/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowLaw

noncomputable section
namespace Dent.Rows
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (Pattern standing travel EqualAt clip tick_eq record inward bond_same)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

def bands (k : ℂ) (v w : Bands) : ℕ → Bands
  | 0 => v
  | 1 => w
  | n+2 => forward k (bands k v w n) (bands k v w (n+1))

def trial (d : ℕ) (e : Mode) (v w : Bands) :=
  history (clip d (weave e v)) (clip d (weave e w))

theorem law (d e v w) :
    Stage1.FreelyEvolves h (fun n => fields (trial d e v w n)) := coupled_free _ _

theorem core (d : ℕ) (e : Mode) (v w : Bands) (n : ℕ) :
    ∀ {r : ℕ} {i : Site}, r+n ≤ d → inside r i →
      EqualAt (trial d e v w n) (weave e (bands e.k v w n)) i := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro r i hr hi
    simp [EqualAt,trial,history,bands,clip,inc hi hr]
  | one =>
    intro r i hr hi
    simp [EqualAt,trial,history,bands,clip,inc hi (show r ≤ d by omega)]
  | more n l m =>
    intro r i hr hi
    rw [bands,← reduced]
    exact tick_eq (l (by omega) hi) (m (by omega) hi) fun j => m (by omega) (outer hi j)

theorem separate (d e v w n) {r : ℕ} {i : Site} (hr : r+n ≤ d) (hi : inside r i) :
    let t := trial d e v w n
    (i 1 % 2 = 1 → t.p i = 0) ∧ (i 1 % 2 = 0 → t.u i = 0) ∧
      (wt (t.p i):ℂ)*t.u i = 0 ∧ right t i = ap (probe t) i := by
  obtain ⟨p,u,_⟩ := core d e v w n hr hi
  simp only [right,p,u,weave,waveRow]
  by_cases b : i 1 % 2 = 0
  · have j : i 1 % 2 ≠ 1 := by omega
    simp only [inactive evenMode i j,mul_zero,sub_zero,j,
      false_implies,implies_true,and_self]
  · simp only [inactive e i b,mul_zero,show wt 0 = 0 by simp [wt],Complex.ofReal_zero,
      zero_mul,sub_zero,b,false_implies,implies_true,and_self]

theorem common (d : ℕ) (e f : Mode) (a : e.k = f.k) (v w n) {r i}
    (hr : r+n ≤ d) (hi : inside r i) :
    record (trial d e v w n) i = record (trial d f v w n) i := by
  obtain ⟨x,y,z⟩ := core d e v w n hr hi
  obtain ⟨p,q,g⟩ := core d f v w n hr hi
  simp only [record,x,y,z,p,q,g,weave,waveRow,a]
  by_cases b : i 1 % 2 = 0
  · rw [power _ _ (fac_norm e i b),power _ _ (fac_norm f i b)]
  · rw [inactive e i b,inactive f i b]

theorem same_cut (d : ℕ) (e f : Mode) (a : e.k = f.k) (v w n) {r i}
    (hr : r+1+n ≤ d) (hi : inside r i) :
    inward (trial d e v w n) i = inward (trial d f v w n) i := by
  unfold inward
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · exact bond_same j (common d e f a v w n (by omega) hi) (common d e f a v w n hr (outer hi j))
  · rfl

end Dent.Rows
