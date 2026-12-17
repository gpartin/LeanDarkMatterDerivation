/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Signal

noncomputable section
namespace Dent.Point
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

def seed (z : ℂ) : Slice := ⟨fun i => if i = O then z else 0,fun _ => 0⟩
def a : ℝ := 313/361
def jet (n : ℕ) (t : ℝ) := solution (seed ⟨a,-1⟩) (seed 1) t n
def pulse (t : ℝ) (n : ℕ) := encode t (jet n t)

theorem law (t) : Stage1.FreelyEvolves h (fun n => native (pulse t n)) := by
  simpa only [exact_solution,pulse,jet] using free h (encode t (seed ⟨a,-1⟩)) (encode t (seed 1))

theorem next (t n) : pulse t (n+2) = step h (pulse t n) (pulse t (n+1)) := by
  simp only [pulse,jet,solution,commute]

def still (s : Slice) (i : Site) := s.p i = 0 ∧ s.c i = 19

theorem alone (t) {i} (hi : i ≠ O) : still (pulse t 0) i ∧ still (pulse t 1) i := by
  simp [still,pulse,jet,solution,seed,encode,radius,hi]

theorem untouched {x y : Slice} {i} (u : still x i) (v : still y i)
    (w : ∀ d, (y.c (nb i d)) = 19) : (step h x y).c i = 19 := by
  have e : lap y.c i = 0 := by
    rw [mean_lap,v.2]
    simp only [w,← Finset.sum_mul]
    rw [show ∑ d : C19Neighbor, (c19Weight d:ℂ) = 24 by exact_mod_cast total_weight]
    ring
  norm_num [step,ac,u.2,v.1,v.2,e,wt,Complex.normSq_apply]

theorem zero_step {x y : Slice} {i} (u : still x i) (v : still y i)
    (w : ∀ d, still y (nb i d)) : still (step h x y) i := by
  refine ⟨?_,untouched u v fun d => (w d).2⟩
  have e := at_node x y i v.1
  simpa [area,u.1,fun d => (w d).1] using e

/-- The outer support bound is global, with no boundary condition at a finite box. -/
theorem cone (t : ℝ) (n : ℕ) : ∀ i, ¬ inside n i →
    still (pulse t n) i ∧ still (pulse t (n+1)) i := by
  induction n with
  | zero =>
    intro i e
    exact alone t (fun h => e (by rw [h]; intro j; simp [O]))
  | succ n ih =>
    intro i e
    have b := ih i (fun f => e (inc f (by omega)))
    rw [next]
    refine ⟨b.2,zero_step b.1 b.2 fun d => (ih _ ?_).2⟩
    intro f
    apply e
    have q := outer f (c19Reverse d)
    unfold nb at q
    rwa [infiniteGeometry.neighbor_reverse] at q

def tip (n : ℕ) : Site := ![(n:ℤ),n,0]

theorem incoming (n : ℕ) : nb (tip (n+1)) 6 = tip n := by
  funext j; fin_cases j <;> simp [nb,infiniteGeometry,tip,c19Coord]

theorem unique_path (n : ℕ) (d : C19Neighbor) (hd : d ≠ 6) :
    ¬ inside n (nb (tip (n+1)) d) := by
  have k : ∀ e : C19Neighbor, e ≠ 6 → 0 ≤ c19Coord 0 e ∨ 0 ≤ c19Coord 1 e := by decide
  intro bad
  have x := bad 0
  have y := bad 1
  change |(↑(n+1:ℕ):ℤ) + c19Coord 0 d| ≤ (n:ℤ) at x
  change |(↑(n+1:ℕ):ℤ) + c19Coord 1 d| ≤ (n:ℤ) at y
  have u := (abs_le.mp x).2
  have v := (abs_le.mp y).2
  rcases k d hd with p|p <;> omega

/-- Along an edge diagonal there is a unique shortest C19 path.
The small leading amplitude is distinct from the bulk of the packet. -/
theorem edge_front (t : ℝ) (n : ℕ) :
    (pulse t (n+1)).p (tip n) = (t:ℂ)*(2/361)^n ∧ (pulse t (n+1)).c (tip n) = 19 := by
  induction n with
  | zero =>
    have e : tip 0 = O := by funext j; fin_cases j <;> rfl
    simp [e,pulse,jet,solution,seed,encode,radius]
  | succ n ih =>
    have b := cone t n (tip (n+1)) (by
      intro hh; have e := hh 0; change |(↑(n+1:ℕ):ℤ)| ≤ (n:ℤ) at e; have := (abs_le.mp e).2; omega)
    have other (d) (hd : d ≠ 6) := (cone t n _ (unique_path n d hd)).2
    rw [next]
    refine ⟨?_,untouched b.1 b.2 ?_⟩
    · have e := at_node (pulse t n) (pulse t (n+1)) _ b.2.1
      rw [b.1.1,add_zero,b.2.2,Finset.sum_eq_single_of_mem 6 (Finset.mem_univ _) (by
        intro d _ hd; simp [area,(other d hd).1]),incoming,area,ih.1,ih.2] at e
      rw [e,show c19Weight 6 = 1 by norm_num [c19Weight],pow_succ]
      norm_num; ring
    · intro d
      by_cases eq : d = 6
      · rw [eq,incoming]; exact ih.2
      exact (other d eq).2

end Dent.Point
