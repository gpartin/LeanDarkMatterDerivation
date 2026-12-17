/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Scale
import LeanDarkMatterDerivation.Planes

noncomputable section
namespace Dent.Late
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter

def C (p : Triple) : Triple := fun j => p j - 2/361 * L p j
def D (p : Triple) : Triple := fun j => 2*p j - 2/361 * L p j
def source (p : Triple) : Triple := fun j => -star (p j)*(2*p j - C p j)/19

/-- Data at amplitude zero are coefficients, not a second dynamical model. -/
def Matches (s : Slice) (n : ℕ) (p d : Triple) :=
  ∀ i, inside n i → s.p i = p (plane i) ∧ s.c i = d (plane i)

theorem weak_step {x y : Slice} {n : ℕ} {u v a b : Triple}
    (hx : Matches x n u a) (hy : Matches y (n+1) v b) :
    Matches (advance 0 x y) n (C v - u) (D b - a + source v) := by
  intro i hi
  have pa : lap (product 0 y) i = 19 * L v (plane i) := by
    have p : lap (product 0 y) i = 19 * lap y.p i := by
      simp only [product,lap,scalarC19Laplacian,radius,Complex.ofReal_zero,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [p,local_lap hi (fun j hj => (hy j hj).1)]
  have pb := local_lap (f := y.c) (u := b) hi (fun j hj => (hy j hj).2)
  obtain ⟨xp,xc⟩ := hx i hi
  obtain ⟨yp,yc⟩ := hy i (inc hi (by omega))
  have wn (r : ℂ) : (wt r : ℂ) = star r * r := by
    apply Complex.ext <;> simp [wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
  have w19 : wt 19 = 361 := by norm_num [wt,Complex.normSq_apply]
  simp only [advance,rowP,rowC,pa,pb,yp,xp,yc,xc,radius,C,D,source,Pi.add_apply,Pi.sub_apply]
  norm_num [h,w19]
  simp only [wn,Complex.star_def]
  constructor <;> ring

def box : Finset Site := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-9:ℤ) 9)
def init (u : Triple) : Slice :=
  ⟨fun i => if inside 9 i then u (plane i) else 0,fun _ => 0⟩

theorem init_ok (u : Triple) : Matches (init u) 9 u 0 := by
  intro i hi
  simp [init,hi]

theorem support {i : Site} (hi : i ∉ box) (u : Triple) : (init u).p i = 0 := by
  have outside : ¬ inside 9 i := by
    intro hin
    apply hi
    simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]
    intro a
    simpa using abs_le.mp (hin a)
  simp [init,outside]

theorem smaller {s n m p d} (hs : Matches s n p d) (le : m ≤ n) :
    Matches s m p d := fun i hi => hs i (inc hi le)

end Dent.Late
