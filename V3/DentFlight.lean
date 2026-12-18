import DentSubsequent
import LeanDarkMatterDerivation.Signal
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial


abbrev Background := ℕ → Dent.Slice
def base (s : Background) (n : ℕ) : Q := Dent.native (s n)

/-- The two transverse samples are superposed on the live axial field. -/
def marked (x : Dent.Slice) (u : Layer) : Q :=
  ⟨(Dent.native x).psi, fun i => ![u i,0,x.c i]⟩

def pair (p : ℤ) (a : ℂ) : Layer := fun i =>
  if (i 0 = 0 ∨ i 0 = 1) ∧ i 1 = p ∧ i 2 = p then a else 0

def runAt (s : Background) (p : ℤ) (a : Probe) : History :=
  evolve Wave.tick (marked (s 0) (pair (p-1) (backAmp a))) (marked (s 1) (pair p a.amp))

theorem freeAt (s : Background) (p : ℤ) (a : Probe) :
    Stage1.FreelyEvolves Wave.tick (runAt s p a) := free _ _ _

def leadPlane (p : ℤ) (m : ℕ) := 2*(p+(m:ℤ))
def size (a : Probe) (m : ℕ) := attenuation m * a.amp

theorem blank {p : ℤ} {i : CubicSite} (h : 2*p < depth i) (a : ℂ) : pair p a i = 0 := by
  unfold pair depth at *
  split <;> first | rfl | omega

theorem sameArea (x : Dent.Slice) (u : Layer) (i : CubicSite) :
    W (marked x u) i = W (Dent.native x) i := by
  funext k; fin_cases k <;> simp [W,wedge,marked,Dent.native,Dent.cz,Dent.px]

theorem offRow (x : Dent.Slice) (u : Layer) (i : CubicSite) (z : u i = 0) :
    (marked x u).chi i = (Dent.native x).chi i := by
  funext k; fin_cases k <;> simp [marked,Dent.native,Dent.cz,z]

theorem fromBack (p : ℤ) (i : CubicSite) (a : ℂ) :
    pair p a (back i) = pair (p+1) a i := by
  have k : back i = ![i 0,i 1-1,i 2-1] := by
    funext j
    fin_cases j <;> norm_num [back,nb,infiniteGeometry,c19Coord] <;> ring
  rw [k]
  simp [pair,show i 1-1 = p ↔ i 1 = p+1 by omega,show i 2-1 = p ↔ i 2 = p+1 by omega]

theorem scaleBack (p : ℤ) (a : Probe) (m : ℕ) (i : CubicSite) :
    (stepRatio:ℂ) * pair (p + m) (size a m) (back i) =
    pair (p + ((m+1:ℕ):ℤ)) (size a (m+1)) i := by
  rw [fromBack]
  simp only [Nat.cast_add,Nat.cast_one,← add_assoc]
  unfold pair
  split <;> simp [size,attenuation,pow_succ]
  ring

theorem axialLap (x : Dent.Slice) (u : Layer) (i : CubicSite) (k : Fin 3) :
    lap (marked x u).chi i k = lap (Dent.native x).chi i k -
      if k = 0 then bonds i u else 0 := by
  fin_cases k <;> simp [lap,scalarC19Laplacian,bonds,marked,Dent.native,Dent.cz,nb]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Delay
end DentOptics
