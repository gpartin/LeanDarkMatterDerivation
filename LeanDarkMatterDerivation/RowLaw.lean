/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RowGeometry

noncomputable section
namespace Dent.Rows
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (Pattern standing travel EqualAt clip tick_eq record inward bond_same)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)

structure Bands where
  p : Profile
  u : Profile
  a : Profile
  b : Profile

def weave (e : Mode) (v : Bands) : Duo :=
  ⟨waveRow 0 e v.p,waveRow 1 evenMode v.u,sheet v.a v.b⟩

def kick (k : ℂ) (p a : Profile) (x : ℤ) :=
  -((wt (a x)+wt (p x) : ℝ):ℂ)*p x - 2/361 * star (a x)*line k (a*p) x

def recoil (k : ℂ) (p a b : Profile) (x : ℤ) :=
  -((wt (p x)+3*(wt (a x)-361)^5/19^8 : ℝ):ℂ)*a x -
    2/361*star (p x)*line k (a*p) x - 2*spring a b x

def forward (k : ℂ) (v w : Bands) : Bands :=
  ⟨fun x => 2*w.p x-v.p x+(h:ℂ)^2*kick k w.p w.a x,
   fun x => 2*w.u x-v.u x+(h:ℂ)^2*kick 2 w.u w.b x,
   fun x => 2*w.a x-v.a x+(h:ℂ)^2*recoil k w.p w.a w.b x,
   fun x => 2*w.b x-v.b x+(h:ℂ)^2*recoil 2 w.u w.b w.a x⟩

theorem split_area (e : Mode) (v : Bands) :
    area (row (weave e v)) = waveRow 0 e (v.a*v.p) ∧
    area (probe (weave e v)) = waveRow 1 evenMode (v.b*v.u) := by
  constructor <;> funext i <;> by_cases g : i 1 % 2 = 0
  · simp only [area,row,weave,sheet,waveRow,ite_eq_left g,Pi.mul_apply,mul_assoc]
  · simp only [area,row,weave,waveRow,inactive e i g,mul_zero]
  · have j : i 1 % 2 ≠ 1 := by omega
    simp only [area,probe,weave,waveRow,inactive evenMode i j,mul_zero]
  · simp only [area,probe,weave,sheet,waveRow,ite_eq_right g,Pi.mul_apply,mul_assoc]

theorem power (a b : ℂ) (hb : wt b = 1) : wt (a*b) = wt a := by
  rw [wt,map_mul,show Complex.normSq b = 1 from hb,mul_one];rfl

set_option maxHeartbeats 1400000
theorem force (e : Mode) (v : Bands) (i : Site) :
    left (weave e v) i = kick e.k v.p v.a (i 0)*fac 0 e i ∧
    right (weave e v) i = kick 2 v.u v.b (i 0)*fac 1 evenMode i ∧
    reaction (weave e v) i =
      sheet (recoil e.k v.p v.a v.b) (recoil 2 v.u v.b v.a) i := by
  simp only [left,right,reaction,ac,ap,(split_area e v).1,(split_area e v).2,lap_wave]
  simp only [row,probe,weave,lap_sheet,waveRow,show evenMode.k = 2 from rfl]
  have z : wt 0 = 0 := by simp [wt]
  by_cases g : i 1 % 2 = 0
  · have j : i 1 % 2 ≠ 1 := by omega
    have a := fac_norm e i g
    have t : star (fac 0 e i)*fac 0 e i = 1 := by rw [Sheets.sq,a];simp
    simp only [sheet,ite_eq_left g,inactive evenMode i j,mul_zero,z,power _ _ a,kick,recoil,
      star_mul,star_zero,zero_mul,Complex.ofReal_zero,add_zero,sub_zero]
    refine ⟨by ring,trivial,?_⟩
    linear_combination (-2/361*star (v.p (i 0))*line e.k (v.a*v.p) (i 0)) * t
  · have j : i 1 % 2 = 1 := by omega
    have a := fac_norm evenMode i j
    have t : star (fac 1 evenMode i)*fac 1 evenMode i = 1 := by rw [Sheets.sq,a];simp
    simp only [sheet,ite_eq_right g,inactive e i g,mul_zero,z,power _ _ a,kick,recoil,
      star_mul,star_zero,zero_mul,Complex.ofReal_zero,zero_add,sub_zero]
    refine ⟨trivial,by ring,?_⟩
    push_cast
    linear_combination (-2/361*star (v.u (i 0))*line 2 (v.b*v.u) (i 0)) * t

theorem reduced (e : Mode) (v w : Bands) :
    tick (weave e v) (weave e w) = weave e (forward e.k v w) := by
  simp only [tick,fun i => (force e w i).1,fun i => (force e w i).2.1,
    fun i => (force e w i).2.2]
  simp only [weave,forward]
  congr 1 <;> funext i
  · simp only [waveRow];ring
  · simp only [waveRow];ring
  · unfold sheet;split <;> rfl

end Dent.Rows
