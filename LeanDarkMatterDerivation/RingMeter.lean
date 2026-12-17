/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingArea

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


def level : ℂ := 19-gap
def readU (m : ℝ) (j : ℤ) :=
  2*beta-1+(h:ℂ)^2*(-((wt level+wt beta:ℝ):ℂ)*beta-2/361*star level*da m j)
def readC (m : ℝ) (j : ℤ) :=
  2*level-19+(h:ℂ)^2*(-((3*(wt level-361)^5/19^8:ℝ):ℂ)*level-2*dc m j-
    (wt beta:ℂ)*level-2/361*star beta*da m j)

theorem readout (a b : ℂ) (m : ℝ) (ha : wt a = m) (hb : wt b = m) (i : Site) (e : loaded i) :
    (runRing a b 3).u i = readU m (stencil M i) ∧
    (runRing a b 3).c i = readC m (stencil M i) := by
  have p : (second a b).p i = 0 := by
    rcases e with g|g <;> rw [g]
    · exact axial a b 2 1
    · exact axial a b 2 2
  obtain ⟨x,y,c,d⟩ := projected m i e
  have u : (second a b).u = U := funext fun k => (response a b m ha hb k).1
  have v : (second a b).c = C m := funext fun k => (response a b m ha hb k).2
  have w : lap (area (probe (second a b))) i = da m (stencil M i) := by
    rw [show area (probe (second a b)) = (fun j => C m j*U j) from by
      funext j; simp only [probe,area,u,v]]
    exact d
  change (tick (startRing a b) (second a b)).u i = _ ∧
    (tick (startRing a b) (second a b)).c i = _
  simp only [tick,right,reaction,ap,ac,w]
  simp only [row,probe,p,u,v,x,y,c,star_zero,mul_zero,zero_mul,sub_zero,zero_add,
    Complex.ofReal_zero,show wt 0 = 0 by simp [wt],startRing,(placed i e).1,
    readU,readC,level,and_self]

def axialFlow (a b : ℂ) (n : ℕ) := -outflux h (probe (runRing a b n)) near 4
def reading (m : ℝ) (j : ℤ) := readC m j * readU m j
def responseFlow (m : ℝ) :=
  -(h^2*(2/361)*2*(star (reading m 0)*reading m (-4)).im)

theorem universal (a b : ℂ) (m : ℝ) (ha : wt a = m) (hb : wt b = m) :
    axialFlow a b 3 = responseFlow m := by
  have z : nb near 4 = far := by funext j; fin_cases j <;> rfl
  obtain ⟨n,p⟩ := readout a b m ha hb near (.inl rfl)
  obtain ⟨f,q⟩ := readout a b m ha hb far (.inr rfl)
  obtain ⟨_,_,x,y⟩ := spatial.2.2.1
  simp only [axialFlow,outflux,z,area,probe,n,p,f,q,x,y,show c19Weight 4 = 2 from rfl]
  rfl

set_option maxHeartbeats 2400000 in
theorem sign : responseFlow 1 < 0 := by
  norm_num [responseFlow,reading,readC,readU,h,level,da,dc,gap,alpha,beta,dent,
    wt,Complex.normSq_apply,Complex.star_def,map_ofNat,Complex.mul_re,Complex.mul_im]

end Dent.Ring
