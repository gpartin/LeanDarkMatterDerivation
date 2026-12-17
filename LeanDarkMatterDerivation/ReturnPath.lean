/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReturnReadout

noncomputable section
namespace Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open G

theorem inject : Function.Injective G.val := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp [G.val] at a b
  rw [a,b]

theorem cancel_diff {b g : Site → G} {u v : Field}
    (p : enc e b u) (q : enc e g v) (h : diff b near = diff g near) :
    lap u near = lap v near := by
  have w := congrArg G.val h
  rw [diff_enc p,diff_enc q] at w
  have ep : 0 < e := by unfold e denominator d; positivity
  exact mul_left_cancel₀ (by exact_mod_cast ep.ne' : (e:ℂ) ≠ 0) w

attribute [local irreducible] runRing mixed nearU nearC

/-- The separate stencils agree at the receiving site, while the stencil of
their product changes. The far endpoint has the same area in both histories. -/
theorem return_path :
    lap (runRing 1 (-I) 3).c near = lap (runRing 1 1 3).c near ∧
    lap (runRing 1 (-I) 3).u near = lap (runRing 1 1 3).u near ∧
    lap (area (probe (runRing 1 (-I) 3))) near ≠ lap (area (probe (runRing 1 1 3))) near ∧
    area (probe (runRing 1 (-I) 4)) far = area (probe (runRing 1 1 4)) far := by
  obtain ⟨r,s,t,_,w⟩ := cuts
  have a := cancel_diff (c3_ok spin spin_wt) (c3_ok one one_wt) r
  have b := cancel_diff (u3_ok spin spin_wt) (u3_ok one one_wt) s
  rw [spin_val,one_val] at a b
  refine ⟨a,b,?_,?_⟩
  · intro j
    apply t
    apply inject
    rw [mixed_eq spin spin_wt,mixed_eq one one_wt,spin_val,one_val,j]
  · have m := congrArg G.val w
    rw [far,product_ok spin spin_wt,product_ok one one_wt,spin_val,one_val] at m
    exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast f_pos.ne' : (f:ℂ) ≠ 0)) m

end Dent.Ring.Return
