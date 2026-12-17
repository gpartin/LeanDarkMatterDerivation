/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.RingMeter

noncomputable section
namespace Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


def loopFlow (s : Duo) (j : ℝ) :=
  outflux h (row s) east 7 = j ∧ outflux h (row s) north 6 = j ∧
  outflux h (row s) west 8 = j ∧ outflux h (row s) south 9 = j

theorem cycle_eq (s : Duo) (t a b : ℂ)
    (e : area (row s) east = t*a) (n : area (row s) north = t*b)
    (w : area (row s) west = t*(-a)) (u : area (row s) south = t*(-b)) :
    loopFlow s (h^2*(2/361)*wt t*(star b * a).im) := by
  have j : nb east 7 = north := by funext k;fin_cases k <;> rfl
  have k : nb north 6 = west := by funext k;fin_cases k <;> rfl
  have l : nb west 8 = south := by funext k;fin_cases k <;> rfl
  have m : nb south 9 = east := by funext k;fin_cases k <;> rfl
  simp only [loopFlow,outflux,j,k,l,m,e,n,w,u,
    show c19Weight 7 = 1 from rfl,show c19Weight 6 = 1 from rfl,
    show c19Weight 8 = 1 from rfl,show c19Weight 9 = 1 from rfl]
  simp [wt,Complex.normSq_apply,Complex.mul_im,Complex.mul_re]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem loops (a b : ℂ) (m : ℝ) (ha : wt a = m) (hb : wt b = m) :
    loopFlow (startRing a b) (h^2*(2/361)*wt 19*(star b*a).im) ∧
    loopFlow (second a b) (h^2*(2/361)*wt ((19-dent m)*((313-(m:ℂ))/361))*(star b*a).im) := by
  obtain ⟨e,n,w,u⟩ := values a b
  have r (i : Site) (hi : onRing i) : area (row (second a b)) i =
      (19-dent m)*((313-(m:ℂ))/361)*carrier a b i := by
    obtain ⟨p,c⟩ := ring_value a b m ha hb i hi
    simp only [area,row,c,p,mul_assoc]
  constructor
  · apply cycle_eq <;> simp only [startRing,area,row,e,n,w,u]
  · apply cycle_eq
    · rw [r _ (.inl rfl),e]
    · rw [r _ (.inr (.inr (.inl rfl))),n]
    · rw [r _ (.inr (.inl rfl)),w]
    · rw [r _ (.inr (.inr (.inr rfl))),u]

theorem unit1 : wt 1 = 1 := by simp [wt]
theorem unitI : wt I = 1 := by simp [wt]
theorem turns :
    ∃ x y, 0 < x ∧ 0 < y ∧ loopFlow (startRing 1 (-I)) x ∧ loopFlow (second 1 (-I)) y ∧
      loopFlow (startRing 1 1) 0 ∧ loopFlow (second 1 1) 0 := by
  have a := loops 1 (-I) 1 unit1 (by rw [show wt (-I) = wt I from Complex.normSq_neg _,unitI])
  have b := loops 1 1 1 unit1 unit1
  simp only [star_one,mul_one,Complex.one_im,mul_zero] at b
  refine ⟨_,_,?_,?_,a.1,a.2,b⟩ <;>
    norm_num [wt,h,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,dent]

theorem early_quiet (a b : ℂ) (m : ℝ) (ha : wt a = m) (hb : wt b = m) :
    axialFlow a b 1 = 0 ∧ axialFlow a b 2 = 0 := by
  have z : nb near 4 = far := by funext j; fin_cases j <;> rfl
  have e : area (probe (second a b)) near = area (probe (second a b)) far := by
    have g (i) (hi : loaded i) : area (probe (second a b)) i = (19-gap)*beta := by
      obtain ⟨u,c⟩ := response a b m ha hb i
      obtain ⟨v,d,_,_⟩ := projected m i hi
      simp only [area,probe,u,c,v,d]
    rw [g _ (.inl rfl),g _ (.inr rfl)]
  constructor
  · change -outflux h (probe (startRing a b)) near 4 = _
    norm_num [outflux,z,area,probe,startRing,(placed near (.inl rfl)).1,(placed far (.inr rfl)).1]
  · change -outflux h (probe (second a b)) near 4 = _
    rw [outflux,z,e,Sheets.sq,Complex.ofReal_im,mul_zero,neg_zero]

theorem reference : axialFlow 0 0 3 = 0 := by
  have w : wt 0 = 0 := by simp [wt]
  have e : reading 0 (-4) = reading 0 0 := by simp [reading,readU,readC,dc,da,dent]
  rw [universal 0 0 0 w w,responseFlow,e,Sheets.sq,Complex.ofReal_im,mul_zero,neg_zero]

end Dent.Ring
