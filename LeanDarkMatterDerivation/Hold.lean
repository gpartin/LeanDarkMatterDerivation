/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Persistence

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open Filter

/-- Restoring acceleration if the local and area terms containing Ψ are separated
algebraically. The actual update always uses the complete reaction. -/
def recovery (s : Duo) :=
  -((3*(wt (s.c O)-361)^5/19^8 : ℝ):ℂ)*s.c O - 2*lap s.c O
def rise (s : Duo) := (star (s.c O) * recovery s).re
def residual (s : Duo) := (star (s.c O) * reaction s O).re

def supported (s : Duo) : Prop :=
  0 < outflux h (row s) O 3 ∧
  0 < wt (s.c O) ∧ wt (s.c O) < wt (s.c R) ∧
  0 < rise s ∧ 2*|residual s| < rise s

variable (d : ProfileData)
theorem recovered (n) :
    rise (embed (medium d n)) = d.a*(lift d.a*d.a + 24*(d.b-d.a)) := by
  have eq : recovery (embed (medium d n)) =
      ((lift d.a*d.a + 24*(d.b-d.a):ℝ):ℂ) := by
    simp only [recovery,embed,cPower,χlap]
    simp only [substrate]
    rw [show level d (O 0) = d.a by rfl, show level d (O 0+1) = d.b by rfl]
    unfold lift;push_cast;ring
  rw [rise,eq]
  change (star (d.a:ℂ) * _).re = _
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]

theorem live (n) : supported (test d 0 n) := by
  rw [unprobed]
  have hp : 0 < rise (embed (medium d n)) := by
    rw [recovered]; exact mul_pos d.inside ((maintained d).2 n).2.2.2.2
  have eq : reaction (embed (medium d n)) O = 0 := by
    rw [reaction,show row (embed (medium d n)) = medium d n from rfl,radial]
    simp [embed,wt]
  refine ⟨((maintained d).2 n).1,?_,?_,hp,?_⟩
  · change 0 < wt ((medium d n).c O)
    rw [cPower,show level d (O 0) = d.a from rfl];exact pow_pos d.inside _
  · change wt ((medium d n).c O) < wt ((medium d n).c R)
    rw [cPower,cPower,show level d (O 0) = d.a from rfl,show level d (R 0) = d.b from rfl]
    nlinarith [d.deep,d.inside]
  · simpa [residual,eq] using hp

theorem for_layer (n : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), supported (test d t n) := by
  let x := fun t => test d t n
  have c : Smooth x := test_cont d n
  have a := (c O).2.2
  have b := (c R).2.2
  have j := (c O).1
  have p := (c (nb O 3)).1
  have q := (c (nb O 3)).2.2
  have cur : Continuous (fun t => outflux h (row (x t)) O 3) := by
    simp only [outflux,area,row];fun_prop
  have l := (both_cont c O).2.2
  have r : Continuous (fun t => rise (x t)) := by
    simp only [rise,recovery];fun_prop
  have z := react_cont c O
  have e : Continuous (fun t => 2*|residual (x t)|) := by
    simp only [residual];fun_prop
  obtain ⟨h1,h2,h3,h4,h5⟩ := live d n
  have ca : Continuous (fun t => wt ((x t).c O)) := wt_cont.comp a
  have cb : Continuous (fun t => wt ((x t).c R)) := wt_cont.comp b
  have f : ∀ᶠ t in 𝓝 (0:ℝ), 0 < wt ((x t).c R) - wt ((x t).c O) :=
    (cb.sub ca).continuousAt.eventually (lt_mem_nhds (sub_pos.mpr h3))
  have g : ∀ᶠ t in 𝓝 (0:ℝ), 0 < rise (x t) - 2*|residual (x t)| :=
    (r.sub e).continuousAt.eventually (lt_mem_nhds (sub_pos.mpr h5))
  filter_upwards [cur.continuousAt.eventually (lt_mem_nhds h1),
    ca.continuousAt.eventually (lt_mem_nhds h2), f,
    r.continuousAt.eventually (lt_mem_nhds h4),g] with t j1 j2 j3 j4 j5
  exact ⟨j1,j2,sub_pos.mp j3,j4,sub_pos.mp j5⟩

theorem finite_hold (N : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ n ≤ N, supported (test d t n) := by
  induction N with
  | zero =>
    filter_upwards [for_layer d 0] with t ht n hn
    exact Nat.eq_zero_of_le_zero hn ▸ ht
  | succ N ih =>
    filter_upwards [ih,for_layer d (N+1)] with t ht k n hn
    rcases hn.eq_or_lt with e|e
    · rw [e];exact k
    · exact ht n (by omega)

end Dent.Sheets
