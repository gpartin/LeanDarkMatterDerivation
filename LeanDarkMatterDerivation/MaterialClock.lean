/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.StageThree
import LeanDarkMatterDerivation.TransverseEnergy

noncomputable section
namespace Dent.WakeTest.Budget
open Dent.Dynamic (powerAt)
open Dent.Ring.Return
open Dent.Sheets hiding field
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G

open Dent.WakeTest.Memory
open Ring.Plane (share share_id)
open Inference.Region (ball enclosed gather)
open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2


/-- Intensity and two quadratures of interference on each directed bond.
The readout knows neither the later χ values nor the inferred source. -/
structure Record where
  /-- Local material intensity. -/
  power : Site → ℝ
  /-- Intensity of the sum of the two endpoint samples. -/
  sumPower : Site → C19Neighbor → ℝ
  /-- Intensity after a negative quarter turn of the neighboring sample. -/
  quarter : Site → C19Neighbor → ℝ

def measure (x : Duo) : Record :=
  ⟨powerAt x,
   fun i j => wt (x.p i + x.p (nb i j)) + wt (x.u i + x.u (nb i j)),
   fun i j => wt (x.p i - I*x.p (nb i j)) + wt (x.u i - I*x.u (nb i j))⟩

def coherence (r : Record) (i : Site) (j : C19Neighbor) : ℂ :=
  ⟨(r.sumPower i j - r.power i - r.power (nb i j))/2,
   (r.quarter i j - r.power i - r.power (nb i j))/2⟩

theorem interference (x i j) :
    coherence (measure x) i j = star (x.p i)*x.p (nb i j) + star (x.u i)*x.u (nb i j) := by
  apply Complex.ext <;>
    simp [coherence,measure,powerAt,wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

def reactionFrom (r : Record) (c : Field) (i : Site) :=
  -((r.power i + 3*(wt (c i)-361)^5/19^8 : ℝ):ℂ)*c i -
    2/361*(24*(r.power i:ℂ)*c i -
      ∑ j, (c19Weight j:ℂ)*coherence r i j*c (nb i j)) - 2*lap c i

theorem from_power (x i) : reactionFrom (measure x) x.c i = reaction x i := by
  simp only [reactionFrom,reaction,ac,mean_lap,interference,area,probe,row]
  have q (z : ℂ) : (wt z:ℂ) = star z*z := (Sheets.sq _).symm
  simp only [measure,powerAt];push_cast
  simp only [q]
  have t (g : Field) :
      (∑ j, (c19Weight j:ℂ)*(star (g i)*g (nb i j))*x.c (nb i j)) =
      star (g i) * ∑ j, (c19Weight j:ℂ)*(x.c (nb i j)*g (nb i j)) := by
    rw [Finset.mul_sum];exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_add,add_mul,Finset.sum_add_distrib,t]
  ring

def mark (c : Field) (r : Record) : Field := fun i => (h:ℂ)^2 * reactionFrom r c i
def flat : Field := fun _ => 19
def at2 (a : Record) : Field := flat + mark flat a
def at3 (a b : Record) : Field := flat + (2:ℕ) • mark flat a + mark (at2 a) b
def at4 (a b c : Record) : Field :=
  flat + (3:ℕ) • mark flat a + (2:ℕ) • mark (at2 a) b + mark (at3 a b) c

def data (s n) := measure (field s n)
theorem impulse (s n i) :
    mark (field s (n+1)).c (data s (n+1)) i =
    (field s (n+2)).c i - 2*(field s (n+1)).c i + (field s n).c i := by
  have w : field s (n+2) = tick (field s n) (field s (n+1)) := by
    unfold field runProbe;rw [Sheets.history]
  rw [mark,data,from_power,w]
  simp only [tick];ring


theorem initialC (s : Bool) (i) : (field s 0).c i = 19 ∧ (field s 1).c i = 19 :=
  stage_three.2.1 s i
attribute [local irreducible] field data mark
theorem recover (s : Bool) :
    at2 (data s 1) = (field s 2).c ∧
    at3 (data s 1) (data s 2) = (field s 3).c ∧
    at4 (data s 1) (data s 2) (data s 3) = (field s 4).c := by
  have f0 : (field s 0).c = flat := funext fun i => (initialC s i).1
  have f1 : (field s 1).c = flat := funext fun i => (initialC s i).2
  have k (i) := impulse s 0 i
  have a (i) : mark flat (data s 1) i = (field s 2).c i - 2*flat i + flat i := by
    simpa only [Nat.reduceAdd,f0,f1] using k i
  have b (i) : mark (field s 2).c (data s 2) i =
      (field s 3).c i - 2*(field s 2).c i + flat i := by
    simpa only [Nat.reduceAdd,f1] using impulse s 1 i
  have v : at2 (data s 1) = (field s 2).c := by
    funext i; rw [at2,Pi.add_apply,a];ring
  have w : at3 (data s 1) (data s 2) = (field s 3).c := by
    funext i;rw [at3,v]
    simp only [Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul,a,b];push_cast;ring
  refine ⟨v,w,?_⟩
  funext i
  have c := impulse s 2 i
  norm_num only [Nat.reduceAdd] at c
  rw [at4,w,v]
  simp only [Pi.add_apply,Pi.smul_apply]
  simp only [nsmul_eq_mul,a,b,c];push_cast;ring

end Dent.WakeTest.Budget
