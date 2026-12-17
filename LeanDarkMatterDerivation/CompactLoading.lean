/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CompactSource

noncomputable section
namespace Dent.Compact
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Dent.Late (inside inc outer)

def flow (s : Duo) := outflux h (row s) O 3
def amount (b : Line) := b.c 0 * b.p 0

theorem local_current (k : ℕ) (e : Pattern) (n : ℕ) (kn : 1+n ≤ k) :
    flow (trial k e n) = h^2*(2/361)*2*
    (star (amount (lines prior launch n)*e.f (-1))*amount (lines prior launch n)).im := by
  have o : inside 0 O := by intro a; simp [O]
  have x := core k e prior launch n (by omega) o
  have y := core k e prior launch n kn (outer o 3)
  simp only [flow,trial,outflux,row,area,x.1,x.2.2,y.1,y.2.2,spread,flat,modulate,
    show O 0 = 0 by rfl,show O 1 = 0 by rfl,show nb O 3 0 = 0 by rfl,
    show nb O 3 1 = -1 by rfl,e.base,mul_one,amount,show c19Weight 3 = 2 from rfl,mul_assoc]

theorem distinction (k n : ℕ) (kn : 1+n ≤ k) :
    flow (trial k travel n) = h^2*(2/361)*2 * wt (amount (lines prior launch n)) ∧
    flow (trial k standing n) = 0 := by
  rw [local_current _ _ _ kn,local_current _ _ _ kn,show standing.f (-1) = -1 from rfl]
  have w : travel.f (-1) = -I := by simp [travel]
  rw [w]
  generalize amount (lines prior launch n) = v
  simp [wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring_nf
  simp

def innerC : ℂ := 19 - 401/(19*361)
def outerC : ℂ := 19 - 373/(19*361)

theorem onset :
    (lines prior launch 2).p 0 = 320/361 ∧
    (lines prior launch 2).c 0 = innerC ∧
    (lines prior launch 2).c 1 = outerC := by
  norm_num [lines,update,prior,launch,kickP,kickC,h,spot,pair,plain,axial,
    wt,Complex.normSq_apply,innerC,outerC]

theorem loading (k : ℕ) (hk : 4 ≤ k) :
    0 < flow (trial k travel 1) ∧ 0 < flow (trial k travel 2) ∧
    0 < clock (trial k travel 2) O ^ 2 ∧
    clock (trial k travel 2) O ^ 2 < clock (trial k travel 2) R ^ 2 ∧
    clock (trial k travel 2) R ^ 2 < 1 := by
  have o : inside 0 O := by intro a; simp [O]
  have x := core k travel prior launch 2 (by omega) o
  have y := core k travel prior launch 2 (by omega) (outer o 0)
  have eq (i : Site) : clock (trial k travel 2) i ^ 2 =
      wt ((trial k travel 2).c i)/361 := by
    change (Real.sqrt (density (cz ((trial k travel 2).c i))) / 19)^2 = _
    rw [den_c,wt,div_pow,Real.sq_sqrt (Complex.normSq_nonneg _)]
    norm_num
  rw [(distinction _ _ (by omega : 1+1 ≤ k)).1,(distinction _ _ (by omega : 1+2 ≤ k)).1,eq,eq]
  simp only [trial,x.2.2,show (freePatch k travel prior launch 2).c R = _ from y.2.2,
    spread,flat,show O 0 = 0 from rfl,show nb O 0 0 = 1 from rfl,amount,onset.1,onset.2.1,onset.2.2]
  norm_num [lines,prior,launch,h,wt,Complex.normSq_apply,spot,innerC,outerC,Complex.mul_re,Complex.mul_im]

end Dent.Compact
