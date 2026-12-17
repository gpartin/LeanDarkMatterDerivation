/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Passage

noncomputable section
namespace Dent
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate
open Complex (I)

/-- The visible indicator is measured from Ψ alone. At a zero it also checks the next
layer, so a single oscillatory node need not count as an empty site. -/
def load (x y : Slice) (i : Site) : ℝ :=
  wt (x.p i) + wt (y.p i - x.p i) / h^2

def vac : Slice := ⟨fun _ => 0, fun _ => 19⟩

theorem constant_lap (z : ℂ) (i : Site) : lap (fun _ => z) i = 0 := by
  simp [lap,scalarC19Laplacian]

theorem resting : step h vac vac = vac := by
  have hx : lap (area vac) = 0 := by funext i; simp [lap,scalarC19Laplacian,area,vac]
  have hc : lap vac.c = 0 := by funext i; exact constant_lap _ _
  unfold step
  simp only [ap,ac,hx,hc]
  norm_num [vac, wt,Complex.normSq_apply]

theorem control_free : Stage1.FreelyEvolves h (fun _ => native vac) := by
  intro n
  have a := native_step h vac vac
  rw [resting] at a
  exact a

/-- The mass term is the one obtained by varying v40.5. For fixed χ at this layer,
the exact Ψ equation has a cubic self-interaction on top of the massive linear term. -/
theorem massive_row (f : Field) (i : Site) :
    ap ⟨f, fun _ => 19⟩ i =
      -(19:ℂ)^2*f i - 2*lap f i - (wt (f i) : ℂ)*f i := by
  have hx : lap (area ⟨f,fun _ => 19⟩) i = 19*lap f i := by
    simp only [lap,scalarC19Laplacian,area,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have ez : wt 19 = 361 := by norm_num [wt,Complex.normSq_apply]
  simp [ap,hx,ez]
  ring

/-- The constant profile has a nonzero linear restoring coefficient at zero amplitude. -/
theorem rest_mass (t : ℝ) (i : Site) :
    ap ⟨fun _ => (t:ℂ), fun _ => 19⟩ i = -361*(t:ℂ) - (t:ℂ)^3 := by
  rw [massive_row,constant_lap]
  simp [wt]
  ring

/-- A launch solely on the two adjacent sites. No initial waves on the other 17 neighbors. -/
def bare : Slice :=
  ⟨fun i => if i = O then (312 - 4*I)/361 else
    if i = R then -(312/361)*I else 0, fun _ => 19⟩

theorem no_aux (i : Site) (ho : i ≠ O) (hr : i ≠ R) :
    bare.p i = 0 ∧ now.p i = 0 := by simp [bare,now,wave,ho,hr]

/-- A common predicate for the minimal two-site pulse and the longer cleared launch. -/
structure Pulse (x : Slice) : Prop where
  initial : ∀ i, x.c i = 19
  origin : x.p O = (312 - 4*I)/361
  dest : x.p R = -(312/361)*I
  finite : ∀ i, i ∉ insert O shell → x.p i = 0

theorem barePulse : Pulse bare := by
  refine ⟨fun _ => rfl, by simp [bare],by simp [bare,R_ne],?_⟩
  intro i h
  simp only [Finset.mem_insert,not_or] at h
  exact (no_aux i h.1 (fun e => h.2 (e.symm ▸
    (show R ∈ shell from Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩)))).1

theorem shaped (B : ℂ) : Pulse (launch B) :=
  ⟨fun _ => rfl, by simp [launch],by simp [launch,R_ne],fun i hi => (compact_launch B i hi).1⟩

def packet (x : Slice) := run h x now

structure Passage (q : ℕ → Slice) : Prop where
  freeHistory : Stage1.FreelyEvolves h (fun n => native (q n))
  compact : ∀ i, i ∉ insert O shell → (q 0).p i = 0 ∧ (q 1).p i = 0
  unmarked : ∀ i, (q 0).c i = 19 ∧ (q 1).c i = 19
  occupied : 0 < wt ((q 0).p O) ∧ wt ((q 1).p O) = 1
  incoming : ∀ i, charge (q 0) (q 1) i = if i = O then 4/361 else 0
  crossing : ∀ d, outflux h (q 1) O d = if d = 0 then 4/361 else 0
  outgoing : ∀ i, charge (q 1) (q 2) i = if i = R then 4/361 else 0
  received : (q 2).p R = 4/361
  empty : (q 2).p O = 0
  depressed : 0 < wt ((q 2).c O) ∧ wt ((q 2).c O) < 361
  stillDepressed : 0 < wt ((q 3).c O) ∧ wt ((q 3).c O) < wt ((q 2).c O)

theorem common (x : Slice) (hx : Pulse x) : Passage (packet x) := by
  have e (i : Site) : (step h x now).c i = (released 0).c i := by
    simp only [released,step,hx.initial,launch]
  have u : (step h x now).p O = 0 := by
    convert source_empty 0 using 1
    simp [released,step,hx.origin,launch]
  have v : (step h x now).p R = 4/361 := by
    convert receiver 0 using 1
    simp [released,step,hx.dest,launch,R_ne]
  have ret : (step h now (step h x now)).c O = (after 0).c O := by
    have ex : (step h x now).c = (released 0).c := funext e
    change 2*(step h x now).c O - now.c O + (h:ℂ)^2*ac (step h x now) O =
      2*(released 0).c O - now.c O + (h:ℂ)^2*ac (released 0) O
    simp only [ac,u,source_empty,ex,star_zero, mul_zero,zero_mul]
  unfold packet
  refine ⟨free _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi; simpa only [run] using And.intro (hx.finite i hi) (compact_launch 0 i hi).2
  · intro i; simp only [run,hx.initial,now,and_self]
  · norm_num [run,now,hx.origin,wt,Complex.normSq_apply,Complex.div_re,Complex.div_im]
  · intro i
    simp only [run]
    by_cases ho : i = O
    · subst i; simpa [charge, hx.origin,launch] using before_charge 0 O
    by_cases hr : i = R
    · subst i; simpa [charge,hx.dest,launch,R_ne] using before_charge 0 R
    simp [charge,now,wave,ho,hr]
  · simpa only [run] using single_outlet
  · intro i
    simp only [run]
    by_cases ho : i = O
    · subst i; simp [charge,u,Ne.symm R_ne]
    by_cases hr : i = R
    · subst i; simpa [charge,v,receiver] using after_charge 0 R
    simp [charge,now,wave,ho,hr]
  · simpa only [run] using v
  · simpa only [run] using u
  · simp only [run,e,dent_O]; exact dent_strict
  · simp only [run,ret,e,dent_O]
    exact later_dent 0

theorem two_site_passage : Passage (packet bare) := common _ barePulse

theorem passage_creates_dent :
    ∃ q : ℕ → Slice, Passage q ∧ (q 3).p O = 0 ∧ load (q 2) (q 3) O = 0 ∧
      0 < wt ((q 2).p R) ∧ wt ((q 3).c O) < wt (vac.c O) := by
  let q := packet (launch launchBias)
  have hp : Passage q := common _ (shaped _)
  have e : (q 3).p O = 0 := by simpa only [q,packet,run,after,released] using empty_twice
  refine ⟨q,hp,e,?_,?_,?_⟩
  · simp [load,hp.empty,e,wt]
  · rw [hp.received]; norm_num [wt,Complex.normSq_apply,Complex.div_re,Complex.div_im]
  · have a : wt (vac.c O) = 361 := by norm_num [vac,wt,Complex.normSq_apply]
    rw [a]; exact hp.stillDepressed.2.trans hp.depressed.2

end Dent
