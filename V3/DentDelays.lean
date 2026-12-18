import DentWindow
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

open Dent.Late Filter Topology
attribute [local irreducible] path trial pattern outcomes

/-- This predicate is about an actual launch with a given offset.
Both the transverse measurement and the clearance check use its wavefront. -/
structure Visit (s : Background) (e : ℝ) (m : ℕ) : Prop where
  free : Stage1.FreelyEvolves Wave.tick (trial s e m)
  advancing : arrives s (-(m:ℤ)) (sampleProbe e) m
  unchanged : ∀ i, depth i = 0 → ∀ n, n ≤ m → same (trial s e m n) (base s n) i
  contact : ∀ i, depth i = 0 →
    (trial s e m (m+1)).psi i = Dent.px ((s (m+1)).p i) ∧
    (trial s e m (m+1)).chi i 2 = (s (m+1)).c i ∧
    Carrier.amp (trial s e m) (m+1) i = pair 0 (attenuation m) i

theorem visit (t e : ℝ) (m : ℕ) (hm : 0 < m) : Visit (path t) e m := by
  refine ⟨?_,incomingRay (pathFree t) _ _ _ hm,?_,reached (pathFree t) e m⟩
  · unfold trial; exact freeAt _ _ _
  · intro i hi n hn
    exact earlier (pathFree t) e m n hn i hi.ge

/-- One background, three separately prepared probes. The last two arrive
with a two-layer low-load bound at the two screen sites. -/
theorem threeDelays (M : ℝ) (hM : 0 < M) :
    ∃ t : ℝ, 0 < t ∧ t < 1/M ∧ Signal (path t) M ∧
      ∀ᶠ e : ℝ in 𝓝[>] 0,
        0 < (backAmp (sampleProbe e)).re ∧
        Visit (path t) e 5 ∧ Visit (path t) e 6 ∧ Visit (path t) e 7 ∧ outcomes (path t) e := by
  obtain ⟨t,ht,sm,r,k⟩ := simultaneous M hM
  refine ⟨t,ht,sm,r,?_⟩
  filter_upwards [examples] with e h
  exact ⟨h.2,visit t e 5 (by decide),visit t e 6 (by decide),visit t e 7 (by decide),
    observations t e ht k⟩

def arrivingLoad (q : History) (m : ℕ) (i : CubicSite) :=
  Dent.wt ((q m).psi i 0) + Dent.wt ((q (m+1)).psi i 0 - (q m).psi i 0) / Dent.h^2

theorem nonnegativeBonds (x : Dent.Slice) (i : CubicSite) : 0 ≤ Dent.Late.bonds x i := by
  have d (v : C3) : 0 ≤ density v :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro e _
  have h : 0 ≤ c19Weight e := by unfold c19Weight; split <;> norm_num
  unfold Stage1.bond
  exact add_nonneg (mul_nonneg (by positivity) (d _)) (mul_nonneg (by positivity) (d _))

/-- The incoming two-layer load is bounded on the illuminated histories themselves. -/
theorem clearedVisit {s : Background} {M e : ℝ} {m : ℕ} (pos : 0 < M)
    (sig : Signal s M) (v : Visit s e m) (hm : m = 6 ∨ m = 7)
    {i : CubicSite} (hi : inside 1 i) (plane : depth i = 0) :
    M * arrivingLoad (trial s e m) m i < deficit (s m) i := by
  have w : measured s M m i := by
    rcases hm with rfl|rfl
    · exact (sig.sites _ hi).2.1
    · exact (sig.sites _ hi).2.2.1
  have j : arrivingLoad (trial s e m) m i = Dent.load (s m) (s (m+1)) i := by
    rw [arrivingLoad,(v.unchanged i plane m le_rfl).1,(v.contact i plane).1]; rfl
  rw [j]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (nonnegativeBonds _ _)) pos.le) w.2.2.1

end Delay
end DentOptics
