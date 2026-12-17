/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingResult

noncomputable section
namespace Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


/-- Real and imaginary integer coefficients. All denominators will be common
positive powers of 19, so comparisons need no floating-point evaluator. -/
structure G where
  x : ℤ
  y : ℤ
  deriving DecidableEq

namespace G

def add (a b : G) : G := ⟨a.x+b.x,a.y+b.y⟩
def sub (a b : G) : G := ⟨a.x-b.x,a.y-b.y⟩
def mul (a b : G) : G := ⟨a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x⟩
def scale (n : ℤ) (a : G) : G := ⟨n*a.x,n*a.y⟩
def bar (a : G) : G := ⟨a.x,-a.y⟩
def mag (a : G) := a.x*a.x + a.y*a.y
def val (a : G) : ℂ := ⟨a.x,a.y⟩

theorem plus (a b : G) : (a.add b).val = a.val + b.val := by
  apply Complex.ext <;> simp [val,add]
theorem minus (a b : G) : (a.sub b).val = a.val - b.val := by
  apply Complex.ext <;> simp [val,sub]
theorem times (a b : G) : (a.mul b).val = a.val * b.val := by
  apply Complex.ext <;> simp [val,mul,Complex.mul_re,Complex.mul_im]
theorem scalar (n : ℤ) (a : G) : (scale n a).val = n*a.val := by
  apply Complex.ext <;> simp [val,scale,Complex.mul_re,Complex.mul_im]
theorem barred (a : G) : a.bar.val = star a.val := by
  apply Complex.ext <;> simp [val,bar]
theorem size (a : G) : (a.mag : ℂ) = star a.val * a.val := by
  apply Complex.ext <;> simp [val,mag,Complex.mul_re,Complex.mul_im]
  ring

def diff (f : Site → G) (i : Site) : G :=
  ⟨stencil (fun j => (f j).x) i,stencil (fun j => (f j).y) i⟩

theorem val_eq (a : G) : a.val = (a.x:ℂ) + I*(a.y:ℂ) := by
  apply Complex.ext <;> simp [val]

theorem diff_eq (f : Site → G) (i : Site) :
    (diff f i).val = lap (fun j => (f j).val) i := by
  let a : Mask := fun j => (f j).x
  let b : Mask := fun j => (f j).y
  have e : (fun j => (f j).val) = fun j => 1*castM a j+I*castM b j := by
    funext j;rw [one_mul,val_eq];rfl
  rw [e,lap_pair,stencil_ok,stencil_ok,one_mul,val_eq];rfl

/-- Representation by a cleared denominator at every lattice site. -/
def enc (d : ℤ) (f : Site → G) (u : Field) := ∀ i, (f i).val = d*u i
theorem diff_enc {d : ℤ} {f : Site → G} {u : Field} (h : enc d f u) (i) :
    (diff f i).val = d * lap u i := by
  rw [diff_eq,← lap_scale]
  simp only [h _]
theorem area_enc {d : ℤ} {f g : Site → G} {u v : Field} (p : enc d f u) (q : enc d g v) :
    enc (d^2) (fun i => (f i).mul (g i)) (fun i => u i * v i) := by
  intro i; rw [times,p i,q i];push_cast;ring

end G

end Dent.Ring.Return
