/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Scale

noncomputable section
namespace Dent.Late
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter

/-- Count both orientations of every bond incident at i, including the full χ spring. -/
def bonds (s : Slice) (i : Site) := 2*∑ d, Stage1.bond d
  (px (s.p i)) (cz (s.c i)) (px (s.p (nb i d))) (cz (s.c (nb i d)))

def costs (t : ℝ) (x y : Slice) (i : Site) :=
  load x y i + 2*∑ d, (c19Weight d/722 * wt (product t x i - product t x (nb i d)) +
    c19Weight d/2 * t^2 * wt (x.c (nb i d) - x.c i))

theorem scale_measure (t : ℝ) (x y : Slice) (i : Site) :
    load (encode t x) (encode t y) i + bonds (encode t x) i = t^2 * costs t x y i := by
  have cd (u v : ℂ) : density (difference (cz u) (cz v)) = wt (v-u) := by
    simp [density,difference,cz,Fin.sum_univ_succ,wt]
  have wd (u v r s : ℂ) :
      density (difference (wedge (cz u) (px v)) (wedge (cz r) (px s))) = wt (u*v-r*s) := by
    simp [density,difference,cz,px,wedge,Fin.sum_univ_succ,wt,sub_eq_add_neg,add_comm]
  rw [costs,mul_add,mul_left_comm (t^2) 2,Finset.mul_sum,bonds]
  apply congrArg₂ (· + ·)
  · simp only [load,encode,← mul_sub,wt_scale]; ring
  · apply congrArg (fun r : ℝ => 2*r)
    apply Finset.sum_congr rfl
    intro d _
    have e (j : Site) : (encode t x).c j * (encode t x).p j = t * product t x j := by
      simp only [encode,product]; ring
    have g (j : Site) : (encode t x).c j - (encode t x).c i =
        ((t^2:ℝ):ℂ) * (x.c j - x.c i) := by
      simp only [encode,radius]; push_cast; ring
    simp only [Stage1.bond,cd,wd,e,g,← mul_sub,wt_scale,V37Substrate.chi0]
    ring

theorem empty_costs {x y : Slice} {i : Site}
    (a : x.p i = 0) (b : y.p i = 0) (c : ∀ d, x.p (nb i d) = 0) :
    costs 0 x y i = 0 := by
  simp [costs,load,product,a,b,c,wt]

@[fun_prop] theorem cont_wt : Continuous wt := by change Continuous (fun z : ℂ => wt z); simp only [wt,Complex.normSq_apply]; fun_prop

set_option maxHeartbeats 600000 in
theorem cont_costs {x y : ℝ → Slice} (hx : Smooth x) (hy : Smooth y) (i : Site) :
    Continuous (fun t => costs t (x t) (y t) i) := by
  have xp (j) := (hx j).1
  have xc (j) := (hx j).2
  have yp (j) := (hy j).1
  have pr (j) : Continuous (fun t => product t (x t) j) := by
    simp only [product,radius]
    fun_prop
  have ld : Continuous (fun t => load (x t) (y t) i) := by
    simp only [load]; fun_prop
  let term := fun d (t : ℝ) => c19Weight d/722 * wt (product t (x t) i - product t (x t) (nb i d)) +
    c19Weight d/2 * t^2 * wt ((x t).c (nb i d) - (x t).c i)
  have single (d) (_ : d ∈ Finset.univ) : Continuous (term d) := by
    simp only [term]; fun_prop
  exact ld.add ((continuous_finsetSum Finset.univ single).const_mul 2)

def deficit (s : Slice) (i : Site) := 361 - wt (s.c i)
theorem scale_deficit (t : ℝ) (x : Slice) (i : Site) :
    deficit (encode t x) i = t^2 * (-delta t (x.c i)) := by
  rw [mul_neg,← density_scale]
  simp [deficit,encode]

theorem scale_charge (t : ℝ) (x y : Slice) (i : Site) :
    charge (encode t x) (encode t y) i = t^2*charge x y i := by
  simp [charge,encode,Complex.mul_re,Complex.mul_im]
  ring

end Dent.Late
