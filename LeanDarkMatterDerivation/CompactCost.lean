/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.CompactGravity

noncomputable section
namespace Dent.Compact
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open LeanEinstein.Stage2 (nativeEnergy)
open Dent.Late (inside inc outer)

def bill (s : ℕ → Duo) := nativeEnergy (fields (s 1)) (fields (s 2)) R

theorem bond_increment (j : C19Neighbor) (z u : ℂ) :
    Stage1.bond j (xy 0 1) (cz 19) (xy z u) (cz 19) -
    Stage1.bond j (xy 0 1) (cz 19) (xy 0 u) (cz 19) =
      c19Weight j / 2 * wt z := by
  norm_num [Stage1.bond,V37Substrate.chi0,xy,cz,wedge,difference,density,Fin.sum_univ_succ,
    wt,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem actual_cost (k : ℕ) (hk : 5 ≤ k) :
    bill (trial k travel) - bill (refRun k) = 3 + 32/361 := by
  have r : inside 1 R := outer (show inside 0 O from by intro a;simp [O]) 0
  have pu : (refRun k 1).u = (trial k travel 1).u := rfl
  have pc : (refRun k 1).c = (trial k travel 1).c := rfl
  have p (i) : (refRun k 1).p i = 0 := by
    simp [refRun,freePatch,history,clip,spread,blank,modulate]
  have a (i) : (trial k travel 1).c i = 19 := (source k travel i).2.2.2.2.2
  have b : (trial k travel 1).p R = 0 := by
    rw [(source k travel R).2.1,show R 0 = 1 from rfl]
    simp [spot]
  have u : (trial k travel 1).u R = 1 := by
    rw [(source k travel R).2.2.2.1,ite_eq_left (inc r (by omega))]
    rfl
  have g (j) : wt ((trial k travel 1).p (nb R j)) =
      if c19Coord 0 j = -1 then 1 else 0 := by
    rw [(source k travel (nb R j)).2.1,ite_eq_left (inc (outer r j) (by omega)),
      show nb R j 0 = 1 + c19Coord 0 j from rfl,spot]
    split_ifs <;> first | omega | simp [travel,unitI,show wt (0:ℂ) = 0 by simp [wt]]
  have l := core k travel prior launch 2 (by omega) r
  have f := core k standing prior blank 2 (by omega) r
  have z : (lines prior blank 2).p 1 = 0 ∧ (lines prior blank 2).c 1 = outerC ∧
      (lines prior blank 2).u 1 = 348/361+I := by
    norm_num [lines,update,prior,blank,launch,kickP,kickU,kickC,h,pair,plain,axial,
      wt,Complex.normSq_apply,outerC]
    ring
  obtain ⟨_,m,_,_,_,n,_,_,_,o,_,_⟩ := boundary_data
  have w : (trial k travel 2).p R = 8/361 := by
    change (freePatch k travel prior launch 2).p R = _
    rw [l.1]
    change second.p 1 * travel.f 0 = _
    rw [travel.base,mul_one,m]
  have w' : (refRun k 2).p R = 0 := by
    rw [refRun,f.1]
    change (lines prior blank 2).p 1 * standing.f 0 = _
    rw [z.1,zero_mul]
  have t : (refRun k 2).u R = (trial k travel 2).u R := by
    rw [refRun,trial,f.2.1,l.2.1]
    exact z.2.2.trans n.symm
  have v : (refRun k 2).c R = (trial k travel 2).c R := by
    rw [refRun,trial,f.2.2,l.2.2]
    exact z.2.1.trans o.symm
  have dif (x y z w : ℂ) : density (difference (xy x y) (xy z w)) = wt (z-x)+wt (w-y) := by
    simp [density,difference,xy,wt,Fin.sum_univ_succ]
  simp only [bill,nativeEnergy,fields,← show nb = infiniteGeometry.neighbor from rfl,
    pc,pu,p,a,b,u,w,w',t,v,dif]
  rw [add_sub_add_comm,← Finset.sum_sub_distrib]
  simp only [bond_increment,g]
  norm_num [Fin.sum_univ_succ,c19Weight,c19Coord, wt,Complex.normSq_apply]
  ring

end Dent.Compact
