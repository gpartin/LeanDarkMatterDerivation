/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowResult

noncomputable section
namespace Dent.Rows
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (Pattern standing travel EqualAt clip tick_eq record inward bond_same)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

def grad (v : Field) (i : Site) :=
  ∑ j, c19Weight j * wt (v i-v (nb i j))

theorem identity (v : Field) (i : Site) :
    grad v i = (∑ j, c19Weight j * (wt (v (nb i j))-wt (v i))) +
      2*(star (v i)*lap v i).re := by
  simp only [grad,lap,scalarC19Laplacian,nb,Finset.mul_sum,Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem row_power (e f : Pattern) (p : Profile) i :
    wt (waveRow 0 (twist e) p i) = wt (waveRow 0 (twist f) p i) := by
  unfold waveRow
  by_cases g : i 1 % 2 = 0
  · rw [power _ _ (fac_norm (twist e) i g),power _ _ (fac_norm (twist f) i g)]
  · rw [inactive _ i g,inactive (twist f) i g]

theorem same_grad (e f : Pattern) (p : Profile) i :
    grad (waveRow 0 (twist e) p) i = grad (waveRow 0 (twist f) p) i := by
  rw [identity,identity,lap_wave,lap_wave]
  simp only [row_power e f p]
  have q (u : Pattern) : star (waveRow 0 (twist u) p i) *
      (line (twist u).k p (i 0)*fac 0 (twist u) i) =
      if i 1 % 2 = 0 then star (p (i 0))*line 0 p (i 0) else 0 := by
    split
    · rename_i h
      have z : star (fac 0 (twist u) i)*fac 0 (twist u) i = 1 := by
        rw [Sheets.sq,fac_norm _ _ h];simp
      rw [waveRow,star_mul,show (twist u).k = 0 from rfl]
      linear_combination star (p (i 0))*line 0 p (i 0) * z
    · rename_i h;rw [inactive _ i h,mul_zero,mul_zero]
  rw [q,q]

def remainder (x : Duo) (i : Site) :=
  ∑ j, c19Weight j * (wt (area (probe x) i-area (probe x) (nb i j))/722 +
    wt (x.c (nb i j)-x.c i)/2)

theorem partition (x y : Duo) i :
    nativeEnergy (fields x) (fields y) i =
      (wt (y.p i-x.p i) + wt (y.u i-x.u i) + wt (y.c i-x.c i))/(2*(1/19:ℝ)^2) +
      ((wt (x.c i)-361)^6/(4*19^8) + wt (x.c i)*(wt (x.p i)+wt (x.u i))/2 +
        (wt (x.p i)+wt (x.u i))^2/4) +
      (grad (area (row x)) i/722 + remainder x i) := by
  rw [WakeTest.Budget.transverse,grad,Finset.sum_div,remainder,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem energy_weave (e f : Pattern) (x y : Bands) i :
    nativeEnergy (fields (weave (twist e) x)) (fields (weave (twist e) y)) i =
    nativeEnergy (fields (weave (twist f) x)) (fields (weave (twist f) y)) i := by
  have vel (g : Mode) : (weave g y).p i - (weave g x).p i = waveRow 0 g (y.p-x.p) i := by
    simp only [weave,waveRow,Pi.sub_apply,sub_mul]
  rw [partition,partition,vel,vel,(split_area (twist e) x).1,(split_area (twist f) x).1,
    same_grad e f,row_power e f]
  simp only [weave,row_power e f]
  rfl

theorem local_energy {x y v w : Duo} {i : Site} (a : EqualAt x v i)
    (b : EqualAt y w i) (c : ∀ j, EqualAt x v (nb i j)) :
    nativeEnergy (fields x) (fields y) i = nativeEnergy (fields v) (fields w) i := by
  rw [WakeTest.Budget.transverse,WakeTest.Budget.transverse]
  simp only [area,row,probe,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,fun j => (c j).1,
    fun j => (c j).2.1,fun j => (c j).2.2]

theorem ongoing (d n) {r i} (b : r+1+n ≤ d) (a : inside r i) :
    nativeEnergy (fields (run d moving true n)) (fields (run d moving true (n+1))) i =
    nativeEnergy (fields (run d still true n)) (fields (run d still true (n+1))) i := by
  have h (e : Pattern) := local_energy
    (core d (twist e) old (start true) n (by omega) a)
    (core d (twist e) old (start true) (n+1) (by omega) a)
    (fun j => core d (twist e) old (start true) n b (outer a j))
  exact (h travel).trans ((energy_weave travel standing _ _ i).trans (h standing).symm)

end Dent.Rows
