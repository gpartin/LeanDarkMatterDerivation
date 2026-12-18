/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowVerdict

noncomputable section
namespace Dent.Recovery
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Dent.Late (inside inc outer)

abbrev Shape := Site → ℝ

/-- Signed deficit in the third component of χ. -/
def embedDent (v : Shape) : Duo := ⟨fun _ => 0, fun _ => 0, fun i => ↑(19-v i : ℝ)⟩

def push (z : ℝ) := 3*(19-z)*(z*(38-z))^5/19^10
def around (v : Shape) (i : Site) := ∑ j, c19Weight j * v (nb i j)
def advance (v w : Shape) (i : Site) :=
  (674/361)*w i - v i + (2/361)*around w i - push (w i)

theorem lap_deficit (v : Shape) i :
    lap (embedDent v).c i = ↑(around v i - 24*v i) := by
  have q : ∑ j : C19Neighbor, c19Weight j * 19 = 24*19 := by
    rw [← Finset.sum_mul,total_weight]
  have t : (∑ j : C19Neighbor, (c19Weight j:ℂ) * (19:ℂ)) = 24*19 := by exact_mod_cast q
  rw [mean_lap]
  simp only [embedDent,around,Complex.ofReal_sub,Complex.ofReal_ofNat,Complex.ofReal_sum,
    Complex.ofReal_mul,mul_sub,Finset.sum_sub_distrib,t]
  ring

theorem reduction (v w : Shape) :
    tick (embedDent v) (embedDent w) = embedDent (advance v w) := by
  have p (x : ℝ) : wt (↑(19-x:ℝ)) = (19-x)^2 := by
    rw [wt,Complex.normSq_ofReal];ring
  have c (i) : (tick (embedDent v) (embedDent w)).c i = (embedDent (advance v w)).c i := by
    simp only [tick,reaction,ac,row,probe,lap_deficit]
    simp only [embedDent,p,star_zero,mul_zero,zero_mul,show wt 0 = 0 by simp [wt],
      Complex.ofReal_zero,sub_zero,zero_add,advance,push,h]
    push_cast
    ring
  have a : lap (area (row (embedDent w))) = 0 := by
    funext i;simp [mean_lap,area,row,embedDent]
  have b : lap (area (probe (embedDent w))) = 0 := a
  have p0 : (tick (embedDent v) (embedDent w)).p = fun _ => 0 := by
    funext i;simp only [tick,left,ap,a];simp [row,embedDent]
  have u0 : (tick (embedDent v) (embedDent w)).u = fun _ => 0 := by
    funext i;simp only [tick,right,ap,b];simp [probe,embedDent]
  have ext (x y : Duo) (a : x.p = y.p) (b : x.u = y.u) (g : x.c = y.c) : x = y := by
    cases x; cases y; congr
  exact ext _ _ p0 u0 (funext c)

def initial (r : ℕ) (d : ℝ) : Shape := fun i => if inside r i then d else 0
def depth (r : ℕ) (d : ℝ) : ℕ → Shape
  | 0 | 1 => initial r d
  | n+2 => advance (depth r d n) (depth r d (n+1))

def state (r d n) := embedDent (depth r d n)

theorem history_eq (r d n) :
    state r d n = history (embedDent (initial r d)) (embedDent (initial r d)) n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n x y =>
    rw [history,← x,← y,state,state,state,depth,reduction]

theorem free (r d) :
    Stage1.FreelyEvolves h (fun n => fields (state r d n)) := by
  simp only [history_eq]
  exact coupled_free _ _

theorem clock_eq (r d n i) :
    clock (state r d n) i = |19-depth r d n i|/19 := by
  change Real.sqrt (density (cz (↑(19-depth r d n i:ℝ)))) / 19 = _
  rw [den_c,wt,Complex.normSq_ofReal,← pow_two,Real.sqrt_sq_eq_abs]

/-- n counts free updates since the last prepared layer. -/
def reached (r : ℕ) (d : ℝ) (n : ℕ) :=
  (19-d/2)/19 ≤ clock (state r d (n+1)) O

def first (p : ℕ → Prop) (n : ℕ) := p n ∧ ∀ j < n, ¬p j
def half (r : ℕ) (d : ℝ) := first (reached r d)

theorem crosses {r d n} (a : depth r d (n+1) O ≤ d/2) : reached r d n := by
  rw [reached,clock_eq]
  exact div_le_div_of_nonneg_right (le_trans (by linarith) (le_abs_self _)) (by norm_num)

theorem before {r d n} (a : depth r d (n+1) O ≤ 19)
    (b : d/2 < depth r d (n+1) O) : ¬ reached r d n := by
  rw [reached,clock_eq,abs_of_nonneg (sub_nonneg.mpr a)]
  exact not_le.mpr (div_lt_div_of_pos_right (by linarith) (by norm_num))

theorem origin (r : ℕ) : inside r O := by intro i;simp [O]

end Dent.Recovery
