/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Decoder

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

def Y (x : ℝ) := r^2 * ratio x
def U (x : ℝ) := 1-h^2*(Y x+bath)
def V (x : ℝ) := 1-h^2*(bath+w (Y x))
def J (x : ℝ) := 1+(V x-48*h^2)*x

def pk (q s x : ℝ) := bath*((U x*a-1-s)^2+j*(U x-q*s)^2)
def ck (x : ℝ) := r^2*(V x^2-2*V x*J x*b+J x^2)
def well (y : ℝ) := (y-361)^6/(4*19^8)+y*bath/2+bath^2/4
def meter (q s : ℝ) :=
  let x := shift q s
  (pk q s x+ck x)/(2*h^2)+well (Y x)+12*r^2*x^2
def actual (q s : ℝ) := nativeEnergy (state (path q s 2)) (state (path q s 3)) O

theorem wpP : wt (P*wave) = bath := by
  rw [wt,Complex.normSq_mul,Complex.normSq_ofReal,← wt,wp,← p2]; ring

theorem readP (q s : ℝ) :
    wt ((advance (hit q s) (after q s)).p O - (after q s).p O) = pk q s (shift q s) := by
  have eq : (advance (hit q s) (after q s)).p O - (after q s).p O =
      (P:ℂ)*((U (shift q s):ℂ)*wave-boost q s) := by
    simp only [advance,after,hit,show mark O s = s by simp [mark],wpP,wc,U,Y]
    push_cast; ring
  rw [eq,wt,Complex.normSq_mul,Complex.normSq_ofReal]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,boost,pk,← im2,show wave.re = a by rfl]
  rw [← p2]
  ring

theorem readC (q s : ℝ) :
    wt ((advance (hit q s) (after q s)).c O - (after q s).c O) = ck (shift q s) := by
  have eq : (advance (hit q s) (after q s)).c O - (after q s).c O =
      (r:ℂ)*((V (shift q s):ℂ)*z-J (shift q s)) := by
    simp only [advance,atCenter]
    simp only [after,hit,show mark O s = s by simp [mark],wpP,wc,J,V,Y]
    push_cast; ring
  rw [eq,wt,Complex.normSq_mul,Complex.normSq_ofReal,← wt,norm_sub z wz,show z.re = b by rfl,ck]
  ring

theorem spring (q s) :
    ∑ d, c19Weight d/2 * wt ((after q s).c (nb O d)-(after q s).c O) =
      12*r^2*shift q s^2 := by
  have eq (d) : (after q s).c (nb O d)-(after q s).c O = ((r*shift q s:ℝ):ℂ) := by
    simp [after,mark,face0,shift0]; ring
  simp only [eq,wt,Complex.normSq_ofReal,← Finset.sum_mul,← Finset.sum_div,total_weight]
  ring

theorem measured (q s) : actual q s = meter q s := by
  have e : path q s 3 = advance (hit q s) (after q s) := by
    rw [← release]; rfl
  rw [actual,e,release,bill,readP,readC,spring]
  simp only [after,show mark O s = s by simp [mark],wc,wpP,meter,well,Y]

end Dent.Inference
