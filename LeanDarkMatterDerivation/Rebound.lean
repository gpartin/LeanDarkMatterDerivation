/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.WakeWitness

noncomputable section
namespace Dent.WakeTest.Memory
open Dent.Ring.Return Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G


/-- With identical initial probes, the extra probe term in the source
equation vanishes at the node. The two-layer memory does not. -/
theorem rebound :
    (runProbe true true 3).p O =
    -1 + (2/130321)*star (dent - 405/6859)*(2*(star dent * (4/361))) := by
  rw [(free_launch true true).2.2.2]
  let y := sample true true true
  have z : y.p O = 0 := source_empty 0
  have a : y.c O = dent - 405/6859 := by simp [y,sample,medium,pad,dent_O]
  have b : lap (area (row y)) O =
      24 * area (row y) O - (2 * (star dent * (4/361)) + 22*0) := by
    apply pair_mean
    intro j
    by_cases hj : j = 0
    · subst j
      change y.c R * y.p R = _
      simp [y,sample,medium,pad,dent_R,receiver,R_ne,Ne.symm wr]
    · have g : y.p (nb O j) = 0 := (release_other 0 j hj).1
      simp [area,row,g,hj]
  change 2*y.p O-wave O+(h:ℂ)^2*left y O = _
  rw [left,ap,b]
  simp only [row,area,z,a,wave_O,h]
  push_cast
  ring

theorem return_load :
    (runProbe true true 2).p O = 0 ∧
    9997/10000 < wt ((runProbe true true 3).p O) ∧
    360 < Dent.load (row (runProbe true true 2)) (row (runProbe true true 3)) O ∧
    Dent.load (row (runProbe true true 2)) (row (runProbe true true 3)) O < 361 := by
  have z := (history_departure true O).2.2 (by decide)
  refine ⟨z,?_⟩
  norm_num [Dent.load,row,h,z,rebound,wt,dent,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]

/-- The next outward bond is across the fixed regional boundary. -/
theorem activity :
    outflux h (row (runProbe true true 1)) O 0 = 4/361 ∧
    nb R 0 ∉ Inference.Region.ball ∧
    0 < outflux h (row (runProbe true true 2)) R 0 := by
  refine ⟨single_outlet 0 |>.trans (by simp),by decide,?_⟩
  let J := nb R 0
  have far : J ∉ shell := by decide
  have q : J ≠ O := by decide
  have r : J ≠ R := by decide
  have v : J ≠ W := by decide
  have l : lap wave J = 2*I := by
    have g : ∀ j, nb J j ≠ O ∧ (nb J j = R ↔ j = 1) := by decide
    rw [mean_lap]
    simp [wave,q,r,fun j => (g j).1,fun j => (g j).2,c19Weight]
  have p : (released 0).p J = -(4/361)*I := by
    rw [release_p,l];simp [wave,q,r,launch,far];ring
  rw [(free_launch true true).2.2.1]
  change 0 < h^2 * (2/361) * c19Weight 0 *
    (star (medium true true J * (released 0).p J) *
      (medium true true R * (released 0).p R)).im
  rw [p,receiver]
  norm_num [h,c19Weight,medium,profile,pad,q,r,v,R_ne,Ne.symm wr,dent,
    Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]

end Dent.WakeTest.Memory
