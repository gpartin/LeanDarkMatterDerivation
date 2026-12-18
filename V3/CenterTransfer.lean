import CenterLift
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

namespace Center
open Dent Dent.Late Filter Topology

def fluxCoeff (n : ℕ) (i : Site) (t : ℝ) := charge (series n t) (series (n+1) t) i

theorem newlinkQ {n m r s : ℕ} {a b : Col} {i : Site}
    (h1 : holds (series n 0) n r a) (h2 : holds (series (n+1) 0) m s b)
    (e : inside r i) (g : inside s i) :
    fluxCoeff n i 0 = (sig a b (idx i 0) (idx i 1) (idx i 2) : ℝ) := by
  obtain ⟨u,v,_⟩ := h1 i e
  obtain ⟨w,z,_⟩ := h2 i g
  simp [fluxCoeff,charge,Complex.mul_im,u,v,w,z,sig,tot,line]
  ring


theorem phaseFlow {i : Site} (hi : inside 1 i) :
    0 < fluxCoeff 28 i 0 ∧ 2 * fluxCoeff 29 i 0 < fluxCoeff 28 i 0 := by
  have a : ∀ x y z : Fin 2,
      let j := x.castLE (by decide : 2 ≤ 5)
      let k := y.castLE (by decide : 2 ≤ 5)
      let l := z.castLE (by decide : 2 ≤ 5)
      0 < sig (dataAt 28) (dataAt 29) j k l ∧ 2 * sig (dataAt 29) (dataAt 30) j k l < sig (dataAt 28) (dataAt 29) j k l := by
    decide +kernel
  have j (k) : (idx i k).val < 2 := Nat.lt_succ_of_le (limit_idx hi k)
  have u : 0 < sig (dataAt 28) (dataAt 29) (idx i 0) (idx i 1) (idx i 2) ∧
      2 * sig (dataAt 29) (dataAt 30) (idx i 0) (idx i 1) (idx i 2) <
        sig (dataAt 28) (dataAt 29) (idx i 0) (idx i 1) (idx i 2) :=
    a ⟨_,j 0⟩ ⟨_,j 1⟩ ⟨_,j 2⟩
  rw [newlinkQ (certifiedHistory 28 (by decide)) (certifiedHistory 29 (by decide)) (inc hi (by decide)) (inc hi (by decide)),
      newlinkQ (certifiedHistory 29 (by decide)) (certifiedHistory 30 (by decide)) (inc hi (by decide)) (inc hi (by decide))]
  exact_mod_cast u

theorem continuousFlux (n i) : Continuous (fluxCoeff n i) := by
  have a : Continuous (fun t => (series n t).p i) := (continuous_solution _ _ n i).1
  have b : Continuous (fun t => (series (n+1) t).p i) := (continuous_solution _ _ (n+1) i).1
  unfold fluxCoeff charge
  fun_prop

theorem phaseScale (n i t) :
    charge (track t n) (track t (n+1)) i = t^2 * fluxCoeff n i t := scale_charge _ _ _ _

theorem loadScale (n i t) :
    load (track t n) (track t (n+1)) i = t^2 * load (series n t) (series (n+1) t) i := by
  simp only [track,load,encode,← mul_sub,wt_scale]
  ring

def transferred (s : Background) (i : Site) :=
  0 < charge (s 28) (s 29) i ∧ charge (s 28) (s 29) i / 2 < ∑ d, outflux h (s 29) i d

attribute [local irreducible] fluxCoeff track series charge
theorem transfers {i : Site} (hi : inside 1 i) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → transferred (track t) i := by
  obtain ⟨a,b⟩ := phaseFlow hi
  filter_upwards [opens (continuousFlux _ _) a,
    rising (continuousFlux _ _) ((continuousFlux _ _).div_const 2) (order b)]
    with t x y ht
  have e := balance h (track t 28) (track t 29) i
  rw [← newupdate t 28,phaseScale 28,phaseScale 29] at e
  rw [transferred,phaseScale 28,← e]
  have hp := sq_pos_of_pos ht
  exact ⟨mul_pos hp x,by linarith only [mul_lt_mul_of_pos_left y hp]⟩

theorem silent {i : Site} (hi : inside 1 i) {n r : ℕ} {a : Col}
    (w : holds (series n 0) n r a) (le : 1 ≤ r)
    (e : ∀ j : K, j.val ≤ 1 → a.u j = 0 ∧ a.v j = 0) : (series n 0).p i = 0 := by
  obtain ⟨x,y,_⟩ := w i (inc hi le)
  have b (k) := e _ (limit_idx hi k)
  apply Complex.ext <;> simp [x,y,line,(b _).1,(b _).2]

theorem quietLayers {i : Site} (hi : inside 1 i) :
    (series 34 0).p i = 0 ∧ (series 35 0).p i = 0 ∧
    (series 36 0).p i = 0 ∧ (series 37 0).p i = 0 :=
  ⟨silent hi (certifiedHistory 34 (by decide)) (by decide) (by decide), silent hi (certifiedHistory 35 (by decide)) (by decide) (by decide),
   silent hi (certifiedHistory 36 (by decide)) (by decide) (by decide), silent hi (certifiedHistory 37 (by decide)) (by decide) (by decide)⟩

end Center
end Delay
end DentOptics
