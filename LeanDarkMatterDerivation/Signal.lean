/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Trace

noncomputable section
namespace Dent.Spatial
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

/-- Same three readings at every site, with the next layer included in the load. -/
def record (s : ℕ → Slice) (M : ℝ) (i : Site) :=
  escaped s i ∧ measured s M 6 i ∧ measured s M 7 i ∧ measured s M 8 i ∧
    surviving s M 5 i ∧ surviving s M 6 i ∧ surviving s M 7 i ∧
    M * |bend s i - spring s i| < bend s i

theorem radius_bound {i} (hi : inside 1 i) : rank i ≤ 3 := by
  have a := limit_idx hi 0
  have b := limit_idx hi 1
  have c := limit_idx hi 2
  unfold rank; omega

theorem temporal {s M i} (hi : inside 1 i) (p : record s M i) :
    0 < sample s 6 i ∧ sample s 6 i < sample s 7 i ∧ sample s 7 i < sample s 8 i := by
  have a : 0 < bottom 6 (rank i) := (constants hi).2
  have b : top 6 (rank i) < bottom 7 (rank i) := by simp [top,bottom]; omega
  have c : top 7 (rank i) < bottom 8 (rank i) := by simp [top,bottom]; omega
  obtain ⟨_,x,y,z,_⟩ := p
  exact ⟨lt_trans (by exact_mod_cast a) x.1,
    x.2.1.trans (lt_trans (by exact_mod_cast b) y.1),
    y.2.1.trans (lt_trans (by exact_mod_cast c) z.1)⟩

theorem separates {i j} (hj : inside 1 j) (h : rank i < rank j) (n : ℕ)
    (hn : n = 6 ∨ n = 7 ∨ n = 8) :
    top n (rank i) < bottom n (rank j) := by
  have le := radius_bound hj
  rcases hn with rfl|rfl|rfl <;> simp [top,bottom] <;> omega

theorem spatial {s M i j} (hj : inside 1 j) (h : rank i < rank j)
    (p : record s M i) (q : record s M j) (n : ℕ) (hn : n = 6 ∨ n = 7 ∨ n = 8) :
    sample s n i < sample s n j := by
  have e : (top n (rank i):ℝ) < bottom n (rank j) := by exact_mod_cast separates hj h n hn
  have aux {k} (a : measured s M k i) (b : measured s M k j)
      (l : (top k (rank i):ℝ) < bottom k (rank j)) :
      sample s k i < sample s k j := a.2.1.trans (l.trans b.1)
  rcases hn with rfl|rfl|rfl
  · exact aux p.2.1 q.2.1 e
  · exact aux p.2.2.1 q.2.2.1 e
  · exact aux p.2.2.2.1 q.2.2.2.1 e

theorem clear_fees {i} (hi : inside 1 i) :
    fee 6 i 0 = 0 ∧ fee 7 i 0 = 0 ∧ fee 8 i 0 = 0 := silence hi

/-- At zero amplitude the same family reduces to the exact stationary control.
The reference signal vanishes too, so the normalized readout is used only for t > 0. -/
theorem off (n : ℕ) : path 0 n = vac := by
  simp [path,encode,radius,vac]

theorem unmarked_control : Stage1.FreelyEvolves h (fun n => native (path 0 n)) ∧
    ∀ n i, deficit (path 0 n) i = 0 := by
  refine ⟨native_path 0,?_⟩
  intro n i
  rw [off]
  norm_num [deficit,vac,wt,Complex.normSq_apply]

attribute [local irreducible] path mode Q gain fee deficit charge reference toll sample
  escaped measured surviving spring bend twoMarks

theorem observes {i} (hi : inside 1 i) (M : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → record (path t) M i := by
  have p := (at_site hi).2.2.2
  have z := clear_fees hi
  have x := in_band (n := 6) M hi z.1 (coeff 6 m6 (inc hi (by decide)) p.1)
  have y := in_band (n := 7) M hi z.2.1 (coeff 7 m7 (inc hi (by decide)) p.2.1)
  have w := in_band (n := 8) M hi z.2.2 (coeff 8 m8 (inc hi (by decide)) p.2.2)
  have a := survives hi M 5 (by decide) (by decide) z.1
  have b := survives hi M 6 (by decide) (by decide) z.2.1
  have c := survives hi M 7 (by decide) (by decide) z.2.2
  filter_upwards [leaves hi,x,y,w,a,b,c,mostly_spring hi M] with t d e f g j k l m ht
  exact ⟨d ht,e ht,f ht,g ht,j ht,k ht,l ht,m ht⟩

structure Signal (s : ℕ → Slice) (M : ℝ) : Prop where
  nativeLaw : Stage1.FreelyEvolves h (fun n => native (s n))
  unmarked : ∀ i, (s 0).c i = 19 ∧ (s 1).c i = 19
  compact : ∀ i, i ∉ supportBox → (s 0).p i = 0 ∧ (s 1).p i = 0
  referenceMarks : twoMarks s
  sites : ∀ i, inside 1 i → record s M i
  grows : ∀ i, inside 1 i →
    0 < sample s 6 i ∧ sample s 6 i < sample s 7 i ∧ sample s 7 i < sample s 8 i
  outward : ∀ i j, inside 1 i → inside 1 j → rank i < rank j →
    ∀ n, n = 6 ∨ n = 7 ∨ n = 8 → sample s n i < sample s n j

/-- A finite field diagnostic. This is an outward-increasing contrast, not a
calibrated central halo. Timing uses a shared phase reference record. -/
theorem extended_dent_after_passage (M : ℝ) (hp : 0 < M) :
    ∃ t : ℝ, 0 < t ∧ t < 1/M ∧ Signal (path t) M := by
  have w := finite_patch (P := fun i t => inside 1 i → 0 < t → record (path t) M i)
    (fun i _ => by
      by_cases hi : inside 1 i
      · exact (observes hi M).mono fun _ h _ => h
      exact Eventually.of_forall fun _ h => False.elim (hi h))
  have a := ((phase_window.and w).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have c : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/M :=
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/M) : ∀ᶠ t in 𝓝 (0:ℝ), t < 1/M).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,⟨ha,hw⟩,hb,hc⟩ := (a.and (b.and c)).exists
  have points (i) (hi : inside 1 i) := hw i (inc hi (by decide)) hi hb
  exact ⟨t,hb,hc,native_path t,baseline t,fun _ hi => outside t hi,ha hb,points,
    fun i hi => temporal hi (points i hi),
    fun i j hi hj hr => spatial hj hr (points i hi) (points j hj)⟩

/-- A positive ordinary kernel cannot turn this ordering into a centrally
concentrated excess if the predicted ordinary deficit is nonincreasing too. -/
theorem wrong_sign {s M i j n} (sig : Signal s M) (hi : inside 1 i) (hj : inside 1 j)
    (h : rank i < rank j) (hn : n = 6 ∨ n = 7 ∨ n = 8)
    {bi bj kernel : ℝ} (ordinary : bj ≤ bi) (pos : 0 < kernel) :
    ((sample s n i - sample s n j) - (bi - bj)) / kernel < 0 := by
  exact div_neg_of_neg_of_pos
    (sub_neg.mpr ((sub_neg.mpr (sig.outward i j hi hj h n hn)).trans_le
      (sub_nonneg.mpr ordinary))) pos

end Dent.Spatial
