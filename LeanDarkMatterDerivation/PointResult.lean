/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Residue

noncomputable section
namespace Dent.Point
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

attribute [local irreducible] D Z E Y jet pulse q0 depth tagAt charge deficit
set_option maxHeartbeats 600000

theorem receivers (d : C19Neighbor) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → 0 < charge (pulse t 2) (pulse t 3) (nb O d) ∧
      0 < deficit (pulse t 3) (nb O d) := by
  have p : 0 < Y (nb O d) := by rw [y_near]; exact mul_pos (by norm_num) (weight_pos d)
  have q : 0 < q0 2 (nb O d) := by rw [node2 _ (face0 d)]; exact sq_pos_of_pos p
  have e : 0 < D 3 (nb O d) := by linarith only [(outer3 (face0 d)).1,p]
  filter_upwards [retains q,lower e] with t x y ht
  exact ⟨by simpa using x ht,by simpa using y ht⟩

theorem outward :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → 0 < ∑ d, outflux h (pulse t 2) O d := by
  have u := center2.2
  rw [← tagZero] at u
  filter_upwards [rising (tagCont 2 O) (continuous_const (y := (1:ℝ))) u] with t e ht
  have b := balance h (pulse t 1) (pulse t 2) O
  rw [← next t 1,(firstCharge t).2,scaleQ] at b
  rw [← b]
  exact sub_pos.mpr (mul_lt_of_lt_one_right (sq_pos_of_pos ht) e)

def outerRead (s : ℕ → Slice) (q : ℝ) (i : Site) :=
  deficit (s 3) i < 3/100*q ∧ deficit (s 4) i < 1/5*q

theorem shellBound :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ i, i ≠ O → outerRead (pulse t) (t^2) i := by
  have k : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, inside 2 i → i ≠ O → 0 < t → outerRead (pulse t) (t^2) i := by
    apply finite_patch
    intro i _
    by_cases h : i = O
    · exact Eventually.of_forall fun _ e => False.elim (e h)
    filter_upwards [upper (outer3 h).2,upper (outer4 h).2] with t a b _ ht
    exact ⟨a ht,b ht⟩
  filter_upwards [k] with t e ht i hi
  by_cases b : inside 2 i
  · exact e i b hi ht
  obtain ⟨x,y⟩ := outside3 t b
  unfold outerRead
  rw [x,y]
  constructor <;> positivity

/-- Contrast and failure of clearance use the very same two readings. -/
def loadedPeak (s : ℕ → Slice) (q : ℝ) (n : ℕ) :=
  0 < deficit (s n) O ∧
  (∀ i, i ≠ O → 60*deficit (s n) i < deficit (s n) O) ∧
  98/100*q < charge (s n) (s (n+1)) O ∧
  2*deficit (s n) O < load (s n) (s (n+1)) O

structure PointResult (s : ℕ → Slice) (t : ℝ) : Prop where
  nativeLaw : Stage1.FreelyEvolves h (fun n => native (s n))
  clean : ∀ i, (s 0).c i = 19 ∧ (s 1).c i = 19
  pointOnly : ∀ i, i ≠ O → still (s 0) i ∧ still (s 1) i
  initialTag : charge (s 0) (s 1) O = t^2 ∧ charge (s 1) (s 2) O = t^2
  exterior : ∀ n i, ¬ inside n i → still (s n) i ∧ still (s (n+1)) i
  moving : ∀ n, (s (n+1)).p (tip n) = (t:ℂ)*(2/361)^n ∧ (s (n+1)).c (tip n) = 19
  current : 0 < ∑ d, outflux h (s 2) O d
  firstShell : ∀ d, 0 < charge (s 2) (s 3) (nb O d) ∧ 0 < deficit (s 3) (nb O d)
  secondShell : 0 < charge (s 3) (s 4) (tip 2)
  concentrated3 : loadedPeak s (t^2) 3
  concentrated4 : loadedPeak s (t^2) 4
  deepens : deficit (s 3) O < deficit (s 4) O

theorem point_launch :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → PointResult (pulse t) t := by
  have k := Filter.eventually_all.mpr receivers
  filter_upwards [k,outward,retains farther,shellBound,lower central3.1,upper central3.2,
    lower central4.1,upper central4.2,retains center3,retains center4] with
    t f g j l x y z w m r ht
  have a := x ht
  have b := y ht
  have c := z ht
  have d := w ht
  have e := m ht
  have h4 := r ht
  have p := sq_pos_of_pos ht
  refine ⟨law t,?_,fun _ hi => alone t hi,firstCharge t,cone t,edge_front t,
    g ht,fun i => f i ht,by simpa using j ht,?_,?_,by linarith only [b,c,p]⟩
  · intro i; simp [pulse,jet,solution,seed,encode,radius]
  · refine ⟨by linarith only [a,p],?_,by linarith only [e,p],?_⟩
    · intro i hi; linarith only [(l ht i hi).1,a,p]
    · linarith only [load_floor (pulse t 3) (pulse t 4) O,e,b,p]
  · refine ⟨by linarith only [c,p],?_,h4,?_⟩
    · intro i hi; linarith only [(l ht i hi).2,c]
    · linarith only [load_floor (pulse t 4) (pulse t 5) O,h4,d,p]

theorem outward_loaded_peak (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ PointResult (pulse t) t := by
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨e,f⟩,g⟩ := ((point_launch.and (gt_mem_nhds hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))) |>.and b).exists
  exact ⟨t,g,f,e g⟩

end Dent.Point
