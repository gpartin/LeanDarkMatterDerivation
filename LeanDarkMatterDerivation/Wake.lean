/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Clearance

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate

/-- The initial dent is confined to exactly the two excited sites, for the whole family. -/
theorem initial_extent (x : Slice) (hx : Pulse x) (i : Site) :
    wt ((packet x 2).c i) < 361 ↔ i = O ∨ i = R := by
  have e : (packet x 2).c i = (released 0).c i := by
    simp only [packet,run,released,step,hx.initial,launch]
  rw [e]
  by_cases ho : i = O
  · subst i; simpa [dent_O] using dent_strict.2
  by_cases hr : i = R
  · subst i; simpa [dent_R,wt] using dent_strict.2
  rw [release_c]
  norm_num [wave,ho,hr,wt,Complex.normSq_apply]

/-- A present-day amplitude diagnostic. Independent of the sign of the χ dent. -/
def clearShell (q : ℕ → Slice) : Prop := ∀ d, ‖(q 2).p (nb O d)‖ ≤ 1

theorem obstruction (x : Slice) (hx : Pulse x) :
    ¬ (load (packet x 2) (packet x 3) O = 0 ∧ clearShell (packet x)) := by
  rintro ⟨hz,hc⟩
  rw [load,(common x hx).empty] at hz
  simp [wt,h] at hz
  obtain ⟨d,hd⟩ := large_neighbor x hx hz
  have hh : 7 < ‖(packet x 2).p (nb O d)‖ := hd
  linarith [hc d]

/-- For the explicit cleared launch *every* other neighbor besides the receiver is large. -/
theorem occupied_shell (d : C19Neighbor) (hd : d ≠ 0) :
    7 < ‖(packet (launch launchBias) 2).p (nb O d)‖ := by
  obtain ⟨k,hk⟩ := large_neighbor _ (shaped launchBias) empty_twice
  change 7 < ‖(released launchBias).p (nb O k)‖ at hk
  have hn : k ≠ 0 := by
    rintro rfl
    change 7 < ‖(released launchBias).p R‖ at hk
    rw [receiver] at hk
    norm_num at hk
  change 7 < ‖(released launchBias).p (nb O d)‖
  rw [(release_other _ _ hd).1]
  rwa [(release_other _ _ hn).1] at hk

/-- Two successive empty layers on a neighborhood preclude a load at its center
one step earlier. This follows from the backward native equation, for any χ. -/
theorem interior (x y : Slice) (i : Site) (hy : y.p i = 0)
    (hs : ∀ d, y.p (nb i d) = 0) (hn : (step h x y).p i = 0) : x.p i = 0 := by
  have e := at_node x y i hy
  simpa [hn,area,hs] using e

def reading (s : Slice) (i : Site) := V37CycleClockLoad.clock (native s) i

theorem reading_sq (s : Slice) (i : Site) :
    reading s i ^ 2 = wt (s.c i)/361 := by
  have nn : 0 ≤ wt (s.c i) := Complex.normSq_nonneg _
  simp only [reading,V37CycleClockLoad.clock,V37CycleClockLoad.y,native,den_c,
    div_pow,Real.sq_sqrt nn]
  norm_num [Stage1Native.chi0]

/-- A magnitude-clock diagnostic only, without equating it to a timing experiment. -/
theorem local_contrast (q : ℕ → Slice) (hq : Passage q) :
    0 < reading (q 3) O ^ 2 ∧ reading (q 3) O ^ 2 < reading (q 2) O ^ 2 ∧
      reading (q 2) O ^ 2 < reading vac O ^ 2 := by
  simp only [reading_sq]
  have v : wt (vac.c O) = 361 := by norm_num [vac,wt,Complex.normSq_apply]
  rw [v]
  exact ⟨by linarith [hq.stillDepressed.1], by linarith [hq.stillDepressed.2],
    by linarith [hq.depressed.2]⟩

end Dent
