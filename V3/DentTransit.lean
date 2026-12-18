import DentArrival
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

variable {s : Background} (law : Stage1.FreelyEvolves Wave.tick (base s))
include law


theorem crossed (p : ℤ) (a : Probe) (m : ℕ) (i : CubicSite)
    (hi : leadPlane p m ≤ depth i) :
    Carrier.amp (runAt s p a) (m+1) i = pair (p+m) (size a m) i ∧
    Carrier.amp (runAt s p a) m i = 0 := by
  obtain ⟨x,y⟩ := arrival law p a m i hi
  simp [Carrier.amp,y.2,x.2,marked,base,Dent.native,Dent.cz]

def index (x : Dent.Slice) (i : CubicSite) (r : ℝ) :=
  -(Dent.wt (x.p i) + 3*(r^2 - Dent.Late.deficit x i)^5/19^8)

theorem transmit (p : ℤ) (a : Probe) (m : ℕ) (i : CubicSite)
    (hi : leadPlane p m ≤ depth i) (r : ℝ) (hr : pair (p+m) (size a m) i = (r:ℂ)) :
    Carrier.amp (runAt s p a) (m+2) i =
    2*(r:ℂ) + (Wave.tick:ℂ)^2*((index (s (m+1)) i r:ℂ)*r +
      2*bonds i (Carrier.amp (runAt s p a) (m+1))) := by
  have u := (arrival law p a m i hi).2
  have k : (runAt s p a (m+1)).psi i = Dent.px ((s (m+1)).p i) := u.1
  have l : (runAt s p a (m+1)).chi i = ![(r:ℂ),0,(s (m+1)).c i] := by
    rw [u.2]; simp [marked,hr]
  have g : (runAt s p a m).chi i 0 = 0 := (crossed law p a m i hi).2
  have f : density ((runAt s p a (m+1)).chi i) - 361 =
      r^2 - Dent.Late.deficit (s (m+1)) i := by
    rw [l]; simp [density,Fin.sum_univ_succ,Dent.Late.deficit,Dent.wt,Complex.normSq_apply];ring
  rw [Carrier.amp,forced (freeAt _ _ _) m,splitC]
  simp only [onC,f,k,g,Dent.den_p]
  simp [index,l,adj,Dent.px]

def flip (i : CubicSite) : CubicSite := ![1-i 0,i 1,i 2]

omit law in
theorem swap (i : CubicSite) (e : C19Neighbor) :
    nb (flip i) (turnEquiv e) = flip (nb i e) := by
  have h : ∀ d, c19Coord 0 (turnEquiv d) = -c19Coord 0 d ∧
      c19Coord 1 (turnEquiv d) = c19Coord 1 d ∧ c19Coord 2 (turnEquiv d) = c19Coord 2 d := by decide
  funext k
  fin_cases k <;> simp [flip,nb,infiniteGeometry,(h e).1,(h e).2.1,(h e).2.2]
  ring

omit law in
theorem pairFlip (p : ℤ) (a : ℂ) (i : CubicSite) : pair p a (flip i) = pair p a i := by
  simp [pair,flip,show 1-i 0 = 0 ∨ i 0 = 0 ↔ i 0 = 0 ∨ i 0 = 1 by omega]

omit law in
theorem bondFlip (x : Layer) (i : CubicSite) (hi : x i = x (flip i)) :
    bonds i x - bonds (flip i) x =
    ∑ e, (c19Weight e:ℂ)*(x (nb i e)-x (flip (nb i e))) := by
  unfold bonds
  conv_lhs => rhs; rw [← Equiv.sum_comp turnEquiv]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by rw [preserveWeight,swap,hi]; ring

end Delay
end DentOptics
