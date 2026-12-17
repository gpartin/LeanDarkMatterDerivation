/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingResponse

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


def dc (m : ℝ) (j : ℤ) := -gap*22 - dent m*(j:ℂ)
def da (m : ℝ) (j : ℤ) :=
  (19*alpha-gap*beta)*22 - 38/361*532 - 2/361*dent m*(j:ℂ)

theorem expression (m : ℝ) (i : Site) :
    C m i * U i = ((19*alpha-gap*beta)*sensor i + (-38/361)*castM (stencil S) i) +
      (-2/361*dent m)*castM M i := by
  by_cases r : onRing i
  · have z : stencil S i = -1 := by
      obtain ⟨p,q,u,v⟩ := spatial.2.1
      rcases r with j|j|j|j <;> rw [j] <;> assumption
    norm_num [C,U,castM,(empty i (distinct r)).1,z];ring
  by_cases e : loaded i
  · obtain ⟨p,_,q,_,_⟩ := placed i e
    norm_num [C,U,castM,p,q,uncovered i r,alpha,beta];ring
  · norm_num [C,U,castM,(empty i e).1,uncovered i r];ring

theorem sum_lap (f g : Field) (i) :
    lap (fun j => f j + g j) i = lap f i + lap g i := by
  simpa using lap_pair f g 1 1 i

theorem projected (m : ℝ) (i : Site) (e : loaded i) :
    U i = beta ∧ C m i = 19-gap ∧ lap (C m) i = dc m (stencil M i) ∧
    lap (fun j => C m j * U j) i = da m (stencil M i) := by
  obtain ⟨x,_,y,z,r⟩ := placed i e
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [U,alpha,beta,x,y];ring
  · simp [C,x,uncovered i r]
  · have l : lap (fun _ => 19) i = 0 := by simp [lap,scalarC19Laplacian]
    have q : C m = fun j => (19:ℂ) + ((-gap)*sensor j + (-dent m)*castM M j) := by
      funext j;unfold C castM;ring
    rw [q,sum_lap,l,lap_pair,lap_sensor,stencil_ok,y]
    unfold dc;push_cast;ring
  · rw [show (fun j => C m j * U j) = _ from funext (expression m),sum_lap,
      lap_pair,lap_scale,lap_sensor,stencil_ok,stencil_ok,y,z]
    unfold da;push_cast;ring

end Dent.Ring
