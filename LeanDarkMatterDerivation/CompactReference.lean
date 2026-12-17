/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CompactSign

noncomputable section
namespace Dent.Compact
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

def blank : Line := { launch with p := fun _ => 0 }
def refRun (k : ℕ) := freePatch k standing prior blank

theorem ref_free (k : ℕ) :
    Stage1.FreelyEvolves h (fun n => fields (refRun k n)) :=
  coupled_free (clip k (spread standing prior)) (clip k (spread standing blank))

def symmetric (b : Line) := ∀ x, b.p (3-x) = b.p x ∧ b.u (3-x) = b.u x ∧ b.c (3-x) = b.c x

theorem preserve {a b : Line} (l : symmetric a) (r : symmetric b) :
    symmetric (update a b) := by
  intro x
  obtain ⟨p,u,c⟩ := l x
  obtain ⟨z,v,d⟩ := r x
  obtain ⟨pm,um,cm⟩ := r (x + -1)
  obtain ⟨pp,up,cp⟩ := r (x + 1)
  simp only [update,kickP,kickU,kickC,plain,axial,Pi.mul_apply,
    show 3-x + -1 = 3-(x+1) by omega,show 3-x+1 = 3-(x + -1) by omega,
    p,u,c,z,v,d,pm,um,cm,pp,up,cp]
  simp only [add_comm (b.c (x+1)) (b.c (x + -1)),
    add_comm (b.c (x+1)*b.p (x+1)) (b.c (x + -1)*b.p (x + -1)),
    add_comm (b.c (x+1)*b.u (x+1)) (b.c (x + -1)*b.u (x + -1)),and_self]

theorem mirror (n : ℕ) : symmetric (lines prior blank n) := by
  have u (x : ℤ) : pair (3-x) = pair x := by
    unfold pair
    split_ifs <;> first | rfl | omega
  induction n using Nat.twoStepInduction with
  | zero => intro x; simp [lines,prior,u]
  | one => intro x; simp [lines,blank,launch,u]
  | more n a b => exact preserve a b

theorem unbiased (k n : ℕ) (hk : 2+n ≤ k) : inward (refRun k n) R = 0 := by
  have hi : inside 1 R := outer (show inside 0 O from by intro a;simp [O]) 0
  let b := lines prior blank n
  have see (i) (a : inside 2 i) :
      area (probe (refRun k n)) i = b.c (i 0) * b.u (i 0) := by
    have z := core k standing prior blank n hk a
    simp only [area,probe,refRun,z.2.1,z.2.2];rfl
  rw [inward,neg_eq_zero]
  apply Finset.sum_eq_zero
  intro j _
  split
  · rename_i hj
    have w : nb R j 0 = 2 := by change 1 + c19Coord 0 j = (2:ℤ); omega
    have a : b.c 2 = b.c 1 := (mirror n 1).2.2
    have v : b.u 2 = b.u 1 := (mirror n 1).2.1
    rw [outflux,see _ (outer hi j),see _ (inc hi (by decide)),w,show R 0 = 1 by rfl,a,v,
      sq,Complex.ofReal_im,mul_zero]
  · rfl

/-- Only the source sites have extra initial energy over the probe-only trial. -/
theorem source_energy (k : ℕ) (e : Pattern) (i : Site) :
    nativeEnergy (fields (trial k e 0)) (fields (trial k e 1)) i -
    nativeEnergy (fields (refRun k 0)) (fields (refRun k 1)) i =
      361/2 * wt ((trial k e 1).p i) := by
  have eq : refRun k 0 = trial k e 0 := (first k standing e)
  have pu : (refRun k 1).u = (trial k e 1).u := rfl
  have pc : (refRun k 1).c = (trial k e 1).c := rfl
  have p : (refRun k 1).p i = 0 := by
    simp [refRun,freePatch,history,clip,spread,blank,modulate]
  have a (x y z w : ℂ) : density (difference (xy x y) (xy z w)) = wt (z-x)+wt (w-y) := by
    simp [density,difference,xy,wt,Fin.sum_univ_succ]
  rw [eq]
  simp only [nativeEnergy,fields,a,pu,pc,p,(source k e i).1,sub_zero,show wt 0 = 0 by simp [wt]]
  ring

end Dent.Compact
