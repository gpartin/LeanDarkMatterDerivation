/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Signs

noncomputable section
namespace Dent.Late
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter

/-- Positive phase charge flows out of the initially loaded patch on layer two.
A gain at the outer planes is tested separately. -/
def passes (s : ℕ → Slice) (i : Site) : Prop :=
  0 < charge (s 1) (s 2) i ∧
  charge (s 1) (s 2) i / 2 < ∑ d, outflux h (s 2) i d ∧
  0 < deficit (s 2) i ∧ 0 < deficit (s 4) i ∧ deficit (s 4) i < deficit (s 5) i

theorem dscale (n : ℕ) (i : Site) (t : ℝ) :
    deficit (story t n) i = t^2*deficitCoeff n i t := scale_deficit t (q n t) i
theorem tscale (n : ℕ) (i : Site) (t : ℝ) :
    charge (story t n) (story t (n+1)) i = t^2*tag n i t :=
  scale_charge t (q n t) (q (n+1) t) i

theorem opens {f : ℝ → ℝ} (hc : Continuous f) (hp : 0 < f 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < f t := (continuous_const (y := (0:ℝ)) |>.tendsto 0).eventually_lt (hc.tendsto 0) hp

theorem halves {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a : 0 < f 0) (b : g 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → t^2*f t/2 < t^2*f t - t^2*g t := by
  have e : g 0 < f 0 / 2 := by rw [b]; exact half_pos a
  filter_upwards [(hg.tendsto 0).eventually_lt ((hf.div_const 2).tendsto 0) e] with t lt ht
  have pos : 0 < t^2 := by positivity
  linarith only [mul_lt_mul_of_pos_left lt pos]

theorem flow (t : ℝ) (i : Site) :
    ∑ d, outflux h (story t 2) i d = t^2*tag 1 i t - t^2*tag 2 i t := by
  have e := balance h (story t 1) (story t 2) i
  rw [← next t 1,tscale 1,tscale 2] at e
  exact e.symm

theorem t1 (i t) : charge (story t 1) (story t 2) i = t^2*tag 1 i t := tscale 1 i t
theorem t4 (i t) : charge (story t 4) (story t 5) i = t^2*tag 4 i t := tscale 4 i t

attribute [local irreducible] story q tag deficitCoeff charge deficit
theorem passage {i : Site} (hi : central i) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → passes (story t) i := by
  have a := (loaded hi).2.1
  have b := (loaded hi).2.2.1
  have c := (loaded hi).2.2.2.1
  have d := (loaded hi).2.2.2.2.1
  have e := (loaded hi).2.2.2.2.2
  have cut := halves (ct 1 i) (ct 2 i) a b
  have more : ∀ᶠ t in 𝓝 (0:ℝ), deficitCoeff 4 i t < deficitCoeff 5 i t :=
    ((cd 4 i).tendsto 0).eventually_lt ((cd 5 i).tendsto 0) e
  filter_upwards [opens (ct 1 i) a,cut,opens (cd 2 i) c,opens (cd 4 i) d,more] with t ha hb hc hd he ht
  have p : 0 < t^2 := by positivity
  simp only [passes,flow,dscale,t1]
  exact ⟨mul_pos p ha,hb ht,mul_pos p hc,mul_pos p hd,mul_lt_mul_of_pos_left he p⟩

theorem less (a b : ℝ) (e : a + 1/1000 < b) : a < b := by linarith

theorem gain {i : Site} (hi : inside 2 i) (e : plane i = 2) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
      charge (story t 1) (story t 2) i < charge (story t 4) (story t 5) i := by
  have hlt : tag 1 i 0 < tag 4 i 0 := less (tag 1 i 0) (tag 4 i 0) (arrived hi e)
  filter_upwards [((ct 1 i).tendsto 0).eventually_lt ((ct 4 i).tendsto 0) hlt] with t a ht
  rw [t1,t4]
  exact mul_lt_mul_of_pos_left a (by positivity)

end Dent.Late
