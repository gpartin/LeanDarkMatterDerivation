/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.SheetAudit

noncomputable section
namespace Dent.Compact
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


/-- Every second transverse sample is sign reversed. -/
structure Pattern where
  f : ℤ → ℂ
  unit : ∀ y, wt (f y) = 1
  swap : ∀ y, f (y + -1) = -f (y+1)
  base : f 0 = 1

def travel : Pattern where
  f y := I ^ y
  unit := unitI
  swap y := by rw [down,up];ring
  base := by simp

def standing : Pattern where
  f y := if y%4 < 2 then 1 else -1
  unit y := by split <;> norm_num [wt]
  swap y := by split <;> split <;> first | omega | ring
  base := by norm_num

def modulate (e : Pattern) (v : Profile) : Field := fun i => v (i 0) * e.f (i 1)

theorem power_eq (e : Pattern) (v : Profile) (i : Site) :
    wt (modulate e v i) = wt (v (i 0)) := by
  change Complex.normSq (_ * _) = _
  rw [map_mul,show Complex.normSq (e.f (i 1)) = 1 from e.unit _,mul_one];rfl

def axial (v : Profile) (x : ℤ) := 20*v x - 4*(v (x + -1)+v (x+1))
def plain (v : Profile) (x : ℤ) := 12*v x - 6*(v (x + -1)+v (x+1))

set_option maxHeartbeats 1200000 in
theorem phase_lap (e : Pattern) (v : Profile) (i : Site) :
    lap (modulate e v) i = modulate e (axial v) i := by
  rw [mean_lap]
  norm_num [modulate,nb,infiniteGeometry,c19Coord,c19Weight,Fin.sum_univ_succ,e.swap,axial]
  ring

structure Line where
  p : Profile
  u : Profile
  c : Profile

def spread (e : Pattern) (b : Line) : Duo :=
  ⟨modulate e b.p,flat b.u,flat b.c⟩

theorem row_lap (e : Pattern) (b : Line) (i) :
    lap (area (row (spread e b))) i = modulate e (axial (b.c * b.p)) i := by
  have r : area (row (spread e b)) = modulate e (b.c * b.p) := by
    funext j; simp [area,row,spread,modulate,flat,mul_assoc]
  rw [r,phase_lap]

theorem probe_lap (e : Pattern) (b : Line) (i) :
    lap (area (probe (spread e b))) i = plain (b.c*b.u) (i 0) :=
  flat_lap (b.c*b.u) i

def kickP (b : Line) (x : ℤ) :=
  -((wt (b.c x)+wt (b.p x):ℝ):ℂ)*b.p x - 2/361 * star (b.c x) * axial (b.c*b.p) x
    - (wt (b.u x):ℂ)*b.p x

def kickU (b : Line) (x : ℤ) :=
  -((wt (b.c x)+wt (b.u x):ℝ):ℂ)*b.u x - 2/361 * star (b.c x) * plain (b.c*b.u) x
    - (wt (b.p x):ℂ)*b.u x

def kickC (b : Line) (x : ℤ) :=
  -((wt (b.p x) + 3*(wt (b.c x)-361)^5/19^8:ℝ):ℂ)*b.c x -
    2/361 * star (b.p x)*axial (b.c*b.p) x - 2*plain b.c x -
    (wt (b.u x):ℂ)*b.c x - 2/361 * star (b.u x)*plain (b.c*b.u) x

def update (a b : Line) : Line :=
  ⟨fun x => 2*b.p x-a.p x+(h:ℂ)^2*kickP b x,
   fun x => 2*b.u x-a.u x+(h:ℂ)^2*kickU b x,
   fun x => 2*b.c x-a.c x+(h:ℂ)^2*kickC b x⟩

theorem reactions (e : Pattern) (b : Line) (i : Site) :
    left (spread e b) i = kickP b (i 0) * e.f (i 1) ∧
    right (spread e b) i = kickU b (i 0) ∧
    reaction (spread e b) i = kickC b (i 0) := by
  simp only [left,right,reaction,ap,ac,row_lap,probe_lap]
  have g : star (e.f (i 1))*e.f (i 1) = 1 := by rw [sq,e.unit,Complex.ofReal_one]
  have f : lap (flat b.c) i = plain b.c (i 0) := flat_lap b.c i
  simp only [row,probe,f,spread,power_eq]
  simp only [flat,modulate,kickP,kickU,kickC,star_mul]
  refine ⟨by ring,trivial,?_⟩
  linear_combination (-2/361 * star (b.p (i 0)) * axial (b.c*b.p) (i 0)) * g

theorem reduced (e : Pattern) (a b : Line) :
    tick (spread e a) (spread e b) = spread e (update a b) := by
  simp only [tick,fun i => (reactions e b i).1,fun i => (reactions e b i).2.1,
    fun i => (reactions e b i).2.2]
  have eq : (fun i => 2*(spread e b).p i - (spread e a).p i +
      (h:ℂ)^2 * (kickP b (i 0)*e.f (i 1))) = (spread e (update a b)).p := by
    funext i
    simp only [spread,modulate,update]
    ring
  rw [eq]
  rfl

end Dent.Compact
