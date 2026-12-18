import DentDensity
import DentStorage
import DentReference
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

open Filter Topology
attribute [local irreducible] train residue

theorem modest {u v : C3} (low : 324 < density u) (high : density v < 370) :
    well u - well v < 409/361 := by
  have p := (show Odd 5 by decide).strictMono_pow (sub_lt_sub_right low 361)
  have q := (show Odd 5 by decide).strictMono_pow (sub_lt_sub_right high 361)
  unfold well
  linarith only [p,q]

theorem smaller (e : ℝ) :
    let a := sampleProbe e
    well ((train a depthDrop 3).chi O) - well ((train a (baseDrop a) 3).chi O) < 409/361 := by
  let a := sampleProbe e
  have x : a.amp = 1 := rfl
  have b : 0 < baseDrop a ∧ baseDrop a < 3/100 := by
    change 0 < 19 - Real.sqrt 360 ∧ 19 - Real.sqrt 360 < 3/100
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 360),Real.sqrt_pos.mpr
      (by norm_num : (0:ℝ) < 360)]
  have k : 0 < rate a.amp depthDrop := by rw [x]; norm_num [rate,depthDrop]
  have v : 18 < axial a depthDrop := by
    unfold axial; unfold depthDrop at *; linarith
  have w : 18 < axial a (baseDrop a) ∧ axial a (baseDrop a) < 19 := by
    rw [axial,atRadius]; constructor <;> linarith
  apply @modest ((train a depthDrop 3).chi O) ((train a (baseDrop a) 3).chi O)
  · rw [delayedDensity]; nlinarith [sq_nonneg (lateral a depthDrop),sq_nonneg (delayedAmp a)]
  · rw [delayedDensity,lateral,atRadius,delayedAmp,x]
    nlinarith [mul_pos (sub_pos.mpr w.2) (show 0 < 19 + axial a (baseDrop a) by linarith)]

theorem secondSign (e : ℝ) (D : Patch) (hd : wide D) :
    let a := sampleProbe e
    secondRead a (baseDrop a) D < secondRead a depthDrop D ∧ secondRead a depthDrop D < 0 := by
  let a := sampleProbe e
  have u := secondLaw a depthDrop (baseDrop a) D hd
  have r := referenceLaw a D hd
  have p : 0 < delayedAmp a := by rw [delayedAmp,show a.amp = 1 by rfl]; norm_num
  have t : 0 < Wave.tick ^2 := by rw [show Wave.tick = 1/19 by rfl]; norm_num
  have h := deeper e
  have l := smaller e
  constructor
  · apply sub_pos.mp; rw [u]
    exact mul_pos p (mul_pos (mul_pos t (sub_pos.mpr h)) p)
  · have m := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left l t) p) p
    unfold correction at r
    unfold changeAt at u
    change secondRead a depthDrop D < 0
    linarith only [u,r,m]

theorem originalStrip (a : Probe) (d : ℝ) (i : CubicSite) :
    (pairTwo a d).chi i 0 = front a.amp i := by
  by_cases k : trailing i
  · have t : i ∉ strip := fun h => by have := stripZero i h; have := separation i k; omega
    simp [pairTwo,k,front,t]
  · simp [pairTwo,k,snapshot,layer]

theorem unchangedFirst (a : Probe) (d : ℝ) (i : CubicSite) :
    (train a d 3).chi i 0 = outWave a d i := by
  have p : (pairOne a).chi i 0 = spot rear (backAmp a) i := by
    by_cases t : i = back rear
    · subst i; simp [pairOne,spot,show back rear ≠ rear by decide]
    · simp [pairOne,t,incident]
  have v : (well ((pairTwo a d).chi i) : ℂ) * (pairTwo a d).chi i 0 =
      Carrier.forcing (snapshot a d) i := by
    rw [emptyForce _ _ rfl]
    by_cases k : trailing i
    · have t : i ∉ strip := fun h => by have := stripZero i h; have := separation i k; omega
      simp [pairTwo,k,snapshot,layer,front,t]
    · simp [pairTwo,k,well]
  rw [trainStep,v,p,oneStep,originalStrip,show (fun j => (pairTwo a d).chi j 0) =
    front a.amp from funext (originalStrip a d)]

theorem sameFirstRead (a : Probe) (d : ℝ) (q : History) (s : Passage a d q) (D : Patch) :
    signal D crossAxis (train a d) 2 = signal D crossAxis q 2 := by
  have v : Carrier.amp (train a d) 3 = Carrier.amp q 3 := by
    funext i; rw [frontAtThree a d q s]; exact unchangedFirst a d i
  have w : Carrier.amp (train a d) 2 = Carrier.amp q 2 := by
    funext i; rw [Carrier.amp,Carrier.amp,trainTwo,s.hit]; exact originalStrip a d i
  rw [signal,signal,w,v]

theorem follows (a : Probe) (d : ℝ) (i : CubicSite) (hi : i ∈ strip) :
    0 < bracket (tag a d 2) (tag a d 3) (back i) 17 := by
  have h : nb (back i) 17 = i := wind i
  have m : trailing (back i) := by unfold trailing; rw [wind]; exact hi
  have k := stripZero i hi
  rw [bracket,h,tagTwo,tagTwo,taggedArrival _ _ _ k]
  simp [clean _ k,m,dotR,front,hi,delayedAmp,Complex.mul_re]
  nlinarith [sq_pos_of_ne_zero a.lit]

theorem positiveWake (a : Probe) (h : baseDrop a < depthDrop) (D : Patch) (hd : wide D) :
    0 < wakeShift a D := by
  rw [wakeLaw a D hd]
  exact mul_pos (by norm_num) (residuePos a h)

theorem firstSign (a : Probe) (D : Patch) (k : CrossingResult a D) :
    0 < signal D crossAxis (train a depthDrop) 2 := by
  rw [sameFirstRead a depthDrop (actual a) (actualPass a) D]
  exact k.neutral.symm.trans_lt k.inward

/-- Incoming side component of the excess carrier energy current on depth one.
For an incoming bond indexed from the receiver, positive neighbour x means
the transfer points toward decreasing x. -/
def lateralFlow (a : Probe) (D : Patch) :=
  ∑ i ∈ D, ∑ e : C19Neighbor, if depth i = 1 then
    (c19Coord 0 e : ℝ) * (Carrier.flow (actual a) 1 i e -
      Carrier.flow (comparison a) 1 i e) else 0

theorem entering (a : Probe) (i : CubicSite) (hi : depth i = 1) (e : C19Neighbor) :
    Carrier.flow (actual a) 1 i e - Carrier.flow (comparison a) 1 i e =
      if nb i e = O then c19Weight e * residue a else 0 := by
  have h : i ≠ O := by intro k; subst i; exact absurd hi (by decide)
  have u (j) : Carrier.amp (actual a) 1 j = Carrier.amp (comparison a) 1 j := rfl
  have l (j) : Carrier.amp (actual a) 2 j = front a.amp j := by
    rw [Carrier.amp,(actualPass a).hit]; rfl
  have r (j) : Carrier.amp (comparison a) 2 j = front a.amp j := by
    rw [Carrier.amp,(controlPass a).hit]; rfl
  have z : front a.amp i = 0 := by
    have t : i ∉ strip := fun k => by have := stripZero i k; omega
    simp [front,t]
  simp only [Carrier.flow,show 1+1=(2:ℕ) by rfl,show 1+2=(3:ℕ) by rfl,u,l,r,equalOff a i h,z]
  by_cases k : nb i e = O
  · simp [Carrier.flux,k,residue,dotR]
    ring
  · simp [equalOff _ _ k,k]

theorem noLateralExcess (a : Probe) (D : Patch) (hd : wide D) : lateralFlow a D = 0 := by
  let f := fun (i : CubicSite) (e : C19Neighbor) =>
    if depth i = 1 ∧ nb i e = O then (c19Coord 0 e:ℝ) * (c19Weight e * residue a) else 0
  have aux : lateralFlow a D = ∑ i ∈ D, ∑ e : C19Neighbor, f i e := by
    unfold lateralFlow
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
    by_cases k : depth i = 1
    · simp [f,k,entering a i k]
    · simp [f,k]
  have col (e : C19Neighbor) : (∑ i ∈ D, f i e) = f (nb O (c19Reverse e)) e := by
    rw [Finset.sum_eq_single (nb O (c19Reverse e))]
    · intro i _ ne
      have h : nb i e ≠ O := by intro k; apply ne; rw [← k,reverseSite]
      simp [f,h]
    · intro h; exact (h ((hd O (by simp [strip])).2 _)).elim
  rw [aux,Finset.sum_comm]
  have b (e : C19Neighbor) : nb (nb O (c19Reverse e)) e = O := by
    simpa only [backTwice] using reverseSite O (c19Reverse e)
  simp only [col,f,b,and_true]
  let count : C19Neighbor → ℤ := fun e =>
    if depth (nb O (c19Reverse e)) = 1 then
      c19Coord 0 e * (if e.val < 6 then 2 else 1) else 0
  have sum : ∑ e, count e = 0 := by
    simp only [C19Neighbor,Fin.sum_univ_succ]
    decide
  have total : (∑ e, (count e:ℝ)) * residue a = 0 := by
    rw [show (∑ e, (count e:ℝ)) = 0 by exact_mod_cast sum,zero_mul]
  refine Eq.trans ?_ total
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  unfold count
  by_cases j : depth (nb O (c19Reverse e)) = 1 <;> by_cases k : e.val < 6 <;>
    simp [j,k,c19Weight]
  ring

/-- The threshold includes both the ordinary material term and the directed
area coupling. This algebraic criterion applies to the one-step delay only. -/
theorem delayedCriterion (a : Probe) (d : ℝ) (D : Patch) (hd : wide D) :
    0 < secondRead a d D ↔ 409/361 <
      well ((train a d 3).chi O) - well ((train a (baseDrop a) 3).chi O) := by
  have s := secondLaw a d (baseDrop a) D hd
  rw [referenceLaw a D hd,correction,changeAt] at s
  have eq : secondRead a d D = (Wave.tick^2 * (delayedAmp a)^2) *
      (well ((train a d 3).chi O) - well ((train a (baseDrop a) 3).chi O) - 409/361) := by
    linear_combination s
  have p : delayedAmp a ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) a.lit) (by norm_num)
  have t : 0 < Wave.tick^2 := by rw [show Wave.tick = 1/19 by rfl]; norm_num
  rw [eq,mul_pos_iff_of_pos_left (mul_pos t (sq_pos_of_ne_zero p)),sub_pos]

theorem straightEntry (a : Probe) (d : ℝ) (D : Patch) :
    projection crossAxis D (delayedPlane a d 2) (delayedPlane a d 3) = 0 := by
  have z (i) : delayedPlane a d 2 i = 0 := by
    by_cases h : depth i = 0
    · simp [delayedPlane,h,tagTwo,clean i h]
    · simp [delayedPlane,h]
  simp [projection,bracket,z,dotR]

theorem twoSignals : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ D, wide D →
    let a := sampleProbe e
    let b := baseDrop a
    CrossingResult a D ∧ 0 < wakeShift a D ∧ lateralFlow a D = 0 ∧
    Stage1.FreelyEvolves Wave.tick (train a depthDrop) ∧
    Stage1.FreelyEvolves Wave.tick (train a b) ∧
    (∀ i ∈ strip, 0 < bracket (tag a depthDrop 2) (tag a depthDrop 3) (back i) 17) ∧
    projection crossAxis D (delayedPlane a depthDrop 2) (delayedPlane a depthDrop 3) = 0 ∧
    0 < signal D crossAxis (train a depthDrop) 2 ∧
    secondRead a b D < secondRead a depthDrop D ∧ secondRead a depthDrop D < 0 := by
  filter_upwards [weakBand,examples] with e w h
  intro D hd
  let a := sampleProbe e
  have k := w D hd
  exact ⟨k,positiveWake a h.1 D hd,noLateralExcess a D hd,unforced a depthDrop,unforced a (baseDrop a),
    follows a depthDrop,straightEntry a depthDrop D,firstSign a D k,secondSign e D hd⟩

end DentOptics
