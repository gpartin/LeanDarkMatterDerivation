/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CompactResult

noncomputable section
namespace Dent.Compact
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


/-- Agreement in the two channels monitored by a local probe. -/
def ReadEq (a b : Duo) (i : Site) := a.u i = b.u i ∧ a.c i = b.c i

/-- A neighbor's source amplitude can enter the local χ force only multiplied
by the local source amplitude. The spring and probe terms remain live. -/
theorem delayed_step {x y v w : Duo} {i : Site} (a : ReadEq x v i) (b : ReadEq y w i)
    (c : ∀ j, ReadEq y w (nb i j)) (p : y.p i = 0) (q : w.p i = 0) :
    ReadEq (tick x y) (tick v w) i := by
  have l : lap y.c i = lap w.c i := lap_eq b.2 fun j => (c j).2
  have u : lap (area (probe y)) i = lap (area (probe w)) i :=
    lap_eq (congrArg₂ (· * ·) b.2 b.1) fun j => congrArg₂ (· * ·) (c j).2 (c j).1
  simp only [ReadEq,tick,right,reaction,ap,ac,u]
  simp only [row,probe,a.1,a.2,b.1,b.2,l,p,q,star_zero,mul_zero,zero_mul,and_self]

/-- Compare a compact launch with an arbitrary source-free probe history.
There is no constraint on the distance, shape or initial phases of the probe. -/
theorem delay (x y v w : Duo) (a : ∀ i, ReadEq x v i) (b : ∀ i, ReadEq y w i)
    (p : ∀ i, x.p i = 0) (q : ∀ i : Site, 0 < i 0 → y.p i = 0)
    (s : ∀ i, v.p i = 0) (t : ∀ i, w.p i = 0) (n : ℕ) :
    ∀ i : Site,
      ((n:ℤ) ≤ i 0 → (history x y n).p i = 0 ∧ (history v w n).p i = 0) ∧
      ((n:ℤ) ≤ i 0 + 1 → ReadEq (history x y n) (history v w n) i) := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun i => ⟨fun _ => ⟨p i,s i⟩,fun _ => a i⟩
  | one => exact fun i => ⟨fun h => ⟨q i (by omega),t i⟩,fun _ => b i⟩
  | more n l m =>
    intro i
    have near (j : C19Neighbor) : i 0 ≤ nb i j 0 + 1 := by
      have h : ∀ j, -1 ≤ c19Coord 0 j := by decide
      change i 0 ≤ i 0 + c19Coord 0 j + 1
      have := h j
      omega
    rw [history,history]
    constructor
    · intro hi
      have z (a b : Duo) (g : a.p i = 0) (h : b.p i = 0) (u : ∀ j, b.p (nb i j) = 0) :
          (tick a b).p i = 0 := by
        simp [tick,left,ap,row,mean_lap,area,g,h,u]
      have e := (l i).1 (by omega)
      have f := (m i).1 (by omega)
      have r (j) := (m (nb i j)).1 (by have := near j; omega)
      exact ⟨z _ _ e.1 f.1 fun j => (r j).1,z _ _ e.2 f.2 fun j => (r j).2⟩
    · intro hi
      have f := (m i).1 (by omega)
      exact delayed_step ((l i).2 (by omega)) ((m i).2 (by omega))
        (fun j => (m (nb i j)).2 (by have := near j; omega)) f.1 f.2

theorem before_front (k : ℕ) (e : Pattern) (n : ℕ) (i : Site) (h : (n:ℤ) ≤ i 0 + 1) :
    ReadEq (trial k e n) (refRun k n) i := by
  let x := clip k (spread e prior)
  let y := clip k (spread e launch)
  let v := clip k (spread standing prior)
  let w := clip k (spread standing blank)
  have a (j) : ReadEq x v j := ⟨rfl,rfl⟩
  have b (j) : ReadEq y w j := ⟨rfl,rfl⟩
  have p (j) : x.p j = 0 := (source k e j).1
  have q (j : Site) (hj : 0 < j 0) : y.p j = 0 := by
    simp [y,clip,spread,modulate,launch,spot,ne_of_gt hj]
  have s (j) : v.p j = 0 := (source k standing j).1
  have t (j) : w.p j = 0 := by simp [w,clip,spread,modulate,blank]
  exact (delay x y v w a b p q s t n i).2 h

end Dent.Compact
