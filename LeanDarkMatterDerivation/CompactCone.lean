/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CompactPhase

noncomputable section
namespace Dent.Compact
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Dent.Late (inside inc outer)

def EqualAt (x y : Duo) (i : Site) :=
  x.p i = y.p i ∧ x.u i = y.u i ∧ x.c i = y.c i

theorem lap_eq {f g : Field} {i : Site} (hi : f i = g i) (hn : ∀ j, f (nb i j) = g (nb i j)) :
    lap f i = lap g i := by
  simp only [mean_lap,hi,hn]

theorem tick_eq {x y v w : Duo} {i : Site} (a : EqualAt x v i) (b : EqualAt y w i)
    (c : ∀ d, EqualAt y w (nb i d)) : EqualAt (tick x y) (tick v w) i := by
  have l : lap y.c i = lap w.c i := lap_eq b.2.2 fun j => (c j).2.2
  have p : lap (area (row y)) i = lap (area (row w)) i :=
    lap_eq (congrArg₂ (· * ·) b.2.2 b.1) fun j => congrArg₂ (· * ·) (c j).2.2 (c j).1
  have u : lap (area (probe y)) i = lap (area (probe w)) i :=
    lap_eq (congrArg₂ (· * ·) b.2.2 b.2.1) fun j => congrArg₂ (· * ·) (c j).2.2 (c j).2.1
  simp only [EqualAt,tick,left,right,reaction,ap,ac,p,u]
  simp only [row,probe,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,l,and_self]

def clip (k : ℕ) (s : Duo) : Duo :=
  ⟨fun i => if inside k i then s.p i else 0,
   fun i => if inside k i then s.u i else 0,
   fun i => if inside k i then s.c i else 19⟩

def freePatch (k : ℕ) (e : Pattern) (a b : Line) :=
  history (clip k (spread e a)) (clip k (spread e b))

def lines (a b : Line) : ℕ → Line
  | 0 => a
  | 1 => b
  | n+2 => update (lines a b n) (lines a b (n+1))

theorem core (k : ℕ) (e : Pattern) (a b : Line) (n : ℕ) :
    ∀ {r : ℕ} {i : Site}, r+n ≤ k → inside r i →
      EqualAt (freePatch k e a b n) (spread e (lines a b n)) i := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro r i hr hi
    simp [EqualAt,freePatch,history,lines,clip,inc hi hr]
  | one =>
    intro r i hr hi
    simp [EqualAt,freePatch,history,lines,clip,inc hi (show r ≤ k by omega)]
  | more n l m =>
    intro r i hr hi
    rw [lines,← reduced]
    exact tick_eq (l (by omega) hi) (m (by omega) hi) fun d => m (by omega) (outer hi d)

def quiet : Duo := ⟨fun _ => 0,fun _ => 0,fun _ => 19⟩
theorem still : tick quiet quiet = quiet := by
  simp [tick,quiet,left,right,reaction,ap,ac,probe,row,wt,area,lap,scalarC19Laplacian,
    Complex.normSq_apply]
  norm_num

theorem finite (k : ℕ) (e : Pattern) (a b : Line) (n : ℕ) :
    ∀ {i}, ¬ inside (k+n) i → EqualAt (freePatch k e a b n) quiet i := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro i hi
    rw [Nat.add_zero] at hi
    simp [freePatch,history,EqualAt,clip,quiet,hi]
  | one =>
    intro i hi
    have z : ¬ inside k i := fun h => hi (inc h (by omega))
    simp [freePatch,history,EqualAt,clip,quiet,z]
  | more n l m =>
    intro i hi
    have a1 := l (i := i) (fun b => hi (inc b (by omega)))
    have a2 := m (i := i) (fun b => hi (inc b (by omega)))
    rw [← still]
    refine tick_eq a1 a2 ?_
    intro d
    apply m
    intro w
    have z := outer w (c19Reverse d)
    unfold nb at z
    rw [infiniteGeometry.neighbor_reverse] at z
    exact hi (inc z (by omega))

end Dent.Compact
