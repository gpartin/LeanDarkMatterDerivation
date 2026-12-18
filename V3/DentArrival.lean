import DentFlight
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial


def same (x y : Q) (i : CubicSite) := x.psi i = y.psi i ∧ x.chi i = y.chi i

theorem localStep {x y : Q} {s : Background} (law : Stage1.FreelyEvolves Wave.tick (base s))
    (m : ℕ) (u : Layer) (i : CubicSite) (old : same x (base s m) i)
    (now : same y (marked (s (m+1)) u) i)
    (around : ∀ e, same y (marked (s (m+1)) u) (nb i e)) (off : u i = 0) :
    same (advance Wave.tick x y)
      (marked (s (m+2)) (fun j => (stepRatio:ℂ)*bonds j u)) i := by
  have row := now.2.trans (offRow _ _ _ off)
  have w (j) (h : same y (marked (s (m+1)) u) j) : W y j = W (base s (m+1)) j := by
    rw [← show W (marked (s (m+1)) u) j = W (base s (m+1)) j from sameArea _ _ _]
    simp only [W,h.1,h.2]
  have eq : lap (W y) i = lap (W (base s (m+1))) i := by
    funext k
    simp only [lap,scalarC19Laplacian,w i now,show ∀ e, W y (infiniteGeometry.neighbor i e) =
      W (base s (m+1)) (infiniteGeometry.neighbor i e) from fun e => w _ (around e)]
  have lc (k) : lap y.chi i k = lap (base s (m+1)).chi i k -
      if k = 0 then bonds i u else 0 := by
    refine Eq.trans ?_ (axialLap (s (m+1)) u i k)
    simp only [lap,scalarC19Laplacian,now.2,show ∀ e, y.chi (infiniteGeometry.neighbor i e) =
      (marked (s (m+1)) u).chi (infiniteGeometry.neighbor i e) from fun e => (around e).2]
  have px : y.psi i = (base s (m+1)).psi i := now.1
  have cx : y.chi i = (base s (m+1)).chi i := row
  constructor
  · change _ = (base s (m+2)).psi i
    rw [forced law m]
    funext k; simp only [advance,advanceRow,px,cx,old.1,eq]
  · funext k
    have e : (advance Wave.tick x y).chi i k = (base s (m+2)).chi i k +
        if k = 0 then (stepRatio:ℂ)*bonds i u else 0 := by
      rw [forced law m]
      simp only [advance,advanceRow,px,cx,old.2,eq,kickC,c3ScaleReal,c3Add,lc]
      split <;> norm_num [stepRatio,show Wave.tick = 1/19 by rfl]
      ring
    rw [e]
    fin_cases k <;> simp [marked,base,Dent.native,Dent.cz]

theorem arrival {s : Background} (law : Stage1.FreelyEvolves Wave.tick (base s))
    (p : ℤ) (a : Probe) (m : ℕ) (i : CubicSite) (hi : leadPlane p m ≤ depth i) :
    same (runAt s p a m) (base s m) i ∧
    same (runAt s p a (m+1)) (marked (s (m+1)) (pair (p+m) (size a m))) i := by
  induction m generalizing i with
  | zero =>
    unfold leadPlane at hi
    refine ⟨⟨rfl,offRow _ _ _ (blank (by omega) _)⟩,?_⟩
    simp only [Nat.cast_zero,add_zero,size,attenuation,pow_zero,one_mul]
    exact ⟨rfl,rfl⟩
  | succ m ih =>
    unfold leadPlane at hi
    obtain ⟨old,now⟩ := ih i (by unfold leadPlane; omega)
    have around (d) := (ih (nb i d) (by unfold leadPlane; rw [stepDepth]; have := bounds d; omega)).2
    let u := pair (p+m) (size a m)
    have z : u i = 0 := blank (by omega) _
    have b : bonds i u = u (back i) := by
      have sameRow (e) (ne : e ≠ 14) : u (nb i e) = u i := by
        rw [z]
        exact blank (by rw [stepDepth]; have := (bounds e).2.2 ne; omega) _
      rw [lastBond i u sameRow,z,sub_zero]
    refine ⟨⟨now.1,now.2.trans (offRow _ _ _ z)⟩,?_⟩
    rw [forced (freeAt s p a) m]
    have h := localStep law m u i old now around z
    refine ⟨h.1,h.2.trans ?_⟩
    simp only [marked,b]
    rw [show (stepRatio:ℂ)*u (back i) = _ from scaleBack p a m i]

end Delay
end DentOptics
