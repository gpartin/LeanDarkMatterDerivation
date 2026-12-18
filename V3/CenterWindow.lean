import CenterDepth
import CenterTransfer
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

namespace Center
open Dent Dent.Late Filter Topology

def remnant (s : Background) (M : ℝ) (m : ℕ) (i : Site) :=
  0 < deficit (s m) i ∧ deficit (s m) i < deficit (s (m+1)) i ∧
  (i ≠ Dent.O → deficit (s (m+1)) i < deficit (s (m+1)) Dent.O) ∧
  M * load (s m) (s (m+1)) i < deficit (s m) i

attribute [local irreducible] series depthCoeff track deficit

theorem during {m r q : ℕ} {i : Site} {a b : Col} (M : ℝ)
    (hi : inside 1 i) (u : holds (series m 0) m r a) (v : holds (series (m+1) 0) (m+1) q b)
    (hr : 1 ≤ r) (hq : 1 ≤ q) (e : testRow a b (idx i 0) (idx i 1) (idx i 2))
    (x : (series m 0).p i = 0) (y : (series (m+1) 0).p i = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → remnant (track t) M m i := by
  obtain ⟨pos,grow,peak⟩ := rowOrder hi u v hr hq e
  have deeper : ∀ᶠ t in 𝓝 (0:ℝ), i ≠ Dent.O →
      depthCoeff (m+1) i t < depthCoeff (m+1) Dent.O t := by
    by_cases h : i = Dent.O
    · exact Eventually.of_forall fun _ n => False.elim (n h)
    exact (rising (newgain_cont _ _) (newgain_cont _ _) (peak h)).mono fun _ a _ => a
  have c : Continuous (fun t => M * load (series m t) (series (m+1) t) i) := by
    have a := (newms m i).1
    have b := (newms (m+1) i).1
    unfold load
    fun_prop
  have low : M * load (series m 0) (series (m+1) 0) i < depthCoeff m i 0 := by
    simpa [load,x,y,wt] using pos
  filter_upwards [opens (newgain_cont _ _) pos,
    rising (newgain_cont _ _) (newgain_cont _ _) grow, deeper, rising c (newgain_cont _ _) low]
    with t h g d l ht
  have z := sq_pos_of_pos ht
  simp only [remnant,newd_eq,loadScale]
  refine ⟨mul_pos z h,mul_lt_mul_of_pos_left g z,fun ne => mul_lt_mul_of_pos_left (d ne) z,?_⟩
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left l z

def region (s : Background) (M : ℝ) :=
  ∀ i, inside 1 i → transferred s i ∧ remnant s M 34 i ∧ remnant s M 35 i ∧ remnant s M 36 i

theorem neighbourhood (M : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → region (track t) M := by
  have w := finite_patch (P := fun i t => inside 1 i → 0 < t →
    transferred (track t) i ∧ remnant (track t) M 34 i ∧ remnant (track t) M 35 i ∧
      remnant (track t) M 36 i) (fun i _ => by
      by_cases hi : inside 1 i
      · obtain ⟨a,b,c⟩ := allDepths hi
        obtain ⟨x,y,z,l⟩ := quietLayers hi
        filter_upwards [transfers hi,
          during M hi (certifiedHistory 34 (by decide)) (certifiedHistory 35 (by decide)) (by decide) (by decide) a x y,
          during M hi (certifiedHistory 35 (by decide)) (certifiedHistory 36 (by decide)) (by decide) (by decide) b y z,
          during M hi (certifiedHistory 36 (by decide)) (certifiedHistory 37 (by decide)) (by decide) (by decide) c z l] with t u v f j _ ht
        exact ⟨u ht,v ht,f ht,j ht⟩
      exact Eventually.of_forall fun _ h => False.elim (hi h))
  exact w.mono fun _ a ht i hi => a _ (inc hi (by decide)) hi ht

theorem incomingCleared {s : Background} {M e : ℝ} {m : ℕ} {i : Site}
    (v : Visit s e m) (w : remnant s M m i) (plane : depth i = 0) :
    M * arrivingLoad (trial s e m) m i < deficit (s m) i := by
  have j : arrivingLoad (trial s e m) m i = load (s m) (s (m+1)) i := by
    rw [arrivingLoad,(v.unchanged i plane m le_rfl).1,(v.contact i plane).1]; rfl
  rw [j]
  exact w.2.2.2

end Center
end Delay
end DentOptics
