/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.DynamicCompare

noncomputable section
namespace Dent.Dynamic
open Dent.Sheets Dent.Rows
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open Dent.Compact (EqualAt clip tick_eq inward)
open Dent.Late (inside inc outer)
open LeanEinstein.Stage2 (nativeEnergy)
open Dent.WakeTest.Scale (beat loading drive live)
open Dent.WakeTest.Budget (measure)

open Dent.WakeTest.Budget (Record coherence interference reactionFrom from_power)
open Dent.WakeTest.Scale (kineticData areaData kinetic_ok area_ok)

/-- Only material intensities and spatial quadratures are supplied after the
two calibrated initial layers. -/
def recover (r : ℕ → Record) : ℕ → Field
  | 0 | 1 => WakeTest.Budget.flat
  | n+2 => fun i => 2*recover r (n+1) i - recover r n i +
      (h:ℂ)^2 * reactionFrom (r (n+1)) (recover r (n+1)) i

def logOf (w : ℕ → Duo) (n : ℕ) := measure (w n)
def calibrated (w : ℕ → Duo) :=
  (w 0).c = WakeTest.Budget.flat ∧ (w 1).c = WakeTest.Budget.flat ∧ ∀ n, w (n+2) = tick (w n) (w (n+1))

theorem reconstruct {w} (a : calibrated w) (n : ℕ) : recover (logOf w) n = (w n).c := by
  induction n using Nat.twoStepInduction with
  | zero => exact a.1.symm
  | one => exact a.2.1.symm
  | more n b c =>
    funext i
    rw [recover,b,c,logOf]
    dsimp only
    rw [from_power,a.2.2 n]
    rfl

def account (r : ℕ → Record) (t : ℕ → Site → ℝ) (n : ℕ) (i : Site) :=
  let c := recover r n
  let k := kineticData (r n) (r (n+1)) (t n) i
  let p := (r n).power i
  (k + wt (recover r (n+1) i - c i))/(2*h^2) +
    ((wt (c i)-361)^6/(4*19^8) + wt (c i)*p/2 + p^2/4) +
    ∑ j, c19Weight j * (areaData (r n) c i j/722 + wt (c (nb i j)-c i)/2)

theorem audit {w} (a : calibrated w) (n i) :
    account (logOf w) (fun j => beat (w j) (w (j+1))) n i =
      nativeEnergy (fields (w n)) (fields (w (n+1))) i := by
  rw [WakeTest.Budget.transverse]
  simp only [account,reconstruct a]
  simp only [logOf,kinetic_ok,area_ok,h]
  rfl

def current (r : ℕ → Record) (n : ℕ) (i : Site) (j : C19Neighbor) :=
  let c := recover r n
  h^2*(2/361)*c19Weight j *
    (star (c (nb i j)) * c i * star (coherence (r n) i j)).im

theorem current_ok {w} (a : calibrated w) (n i j) (e : (w n).p i = 0) :
    current (logOf w) n i j = outflux h (probe (w n)) i j := by
  simp only [current,reconstruct a,logOf,interference,e,star_zero,zero_mul,zero_add,
    outflux,area,probe,star_mul,star_star]
  congr 2
  ring

def aperture (r : ℕ → Record) n i :=
  -∑ j, if c19Coord 0 j = 1 then current r n i j else 0

theorem detector {w} (a : calibrated w) (n i) (e : (w n).p i = 0) :
    aperture (logOf w) n i = inward (w n) i := by
  simp only [aperture,inward,fun j => current_ok a n i j e]

theorem initial (d s) : calibrated (Reload.past d s) := by
  refine ⟨?_,?_,fun _ => rfl⟩ <;> funext i <;>
    simp [Reload.past,trial,history,clip,weave,sheet,Reload.older,
      Reload.input,Rows.old,Rows.start,WakeTest.Budget.flat]

attribute [local irreducible] Reload.loadedTotal Reload.past aperture
theorem measured (d : ℕ) (hd : 7 ≤ d) :
    0 < ∑ j ∈ Finset.range 4, aperture (logOf (Reload.past d true)) (j+2) sensor := by
  have e : (∑ j ∈ Finset.range 4, aperture (logOf (Reload.past d true)) (j+2) sensor) =
      Reload.loadedTotal d := by
    unfold Reload.loadedTotal
    apply Finset.sum_congr rfl
    intro j a
    have u := Finset.mem_range.mp a
    apply detector (initial d true)
    unfold Reload.past
    exact (separate d moving (Reload.older true) (Reload.input true) (j+2) (by omega) here).1 rfl
  rw [e]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,q,_⟩ := Reload.verdict d hd
  exact q

end Dent.Dynamic
