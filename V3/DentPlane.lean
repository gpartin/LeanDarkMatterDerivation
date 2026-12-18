import DentEcho
import DentDecay
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


/-- Pull a detector plane back by diagonal translation. Zero off-plane values
exclude bonds with endpoints in different planes from this one observable. -/
def planeSample (q : History) (n m : ℕ) : Layer := fun i =>
  if depth i = 0 then (q (n+2+m)).chi (nose i n) 0 else 0

def readingAt (D : Patch) (q : History) (n : ℕ) :=
  projection crossAxis D (planeSample q n 0) (planeSample q n 1)

def excessAt (a : Probe) (D : Patch) (n : ℕ) :=
  readingAt D (actual a) n - readingAt D (comparison a) n

theorem shiftLink (i : CubicSite) (n : ℕ) (e : C19Neighbor) :
    nose (nb i e) n = nb (nose i n) e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nextNose,nextNose,ih]
    funext k
    simp [lead,nb,infiniteGeometry]
    ring

theorem firstSample {a : Probe} {d : ℝ} {q : History} (s : Passage a d q) (n : ℕ) :
    planeSample q n 0 = front (attenuation n*a.amp) := by
  funext i
  by_cases hi : depth i = 0
  · simp only [planeSample,hi,ite_true,Nat.add_zero]
    rw [(s.tip n i hi).2]
    by_cases h : i ∈ strip <;> simp [snapshot,layer,front,h,quiet]
  · have h : i ∉ strip := fun e => hi (stripZero _ e)
    simp [planeSample,hi,front,h]

theorem secondSample (a : Probe) (n : ℕ) :
    (fun i => planeSample (actual a) n 1 i - planeSample (comparison a) n 1 i) =
      spot O (memory a n * (attenuation n*a.amp) : ℝ) := by
  funext i
  by_cases hi : depth i = 0
  · simp only [planeSample,hi,ite_true]
    exact echo a n i hi
  · have ne : i ≠ O := by intro e; subst i; exact hi (by decide)
    simp [planeSample,hi,spot,ne]

theorem projectSub (A : Axis) (D : Patch) (x y z : Layer) :
    projection A D x y - projection A D x z =
      projection A D x (fun i => y i - z i) := by
  simp only [projection,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  simp [bracket,dotR,Complex.mul_re]
  ring

theorem planeLaw (a : Probe) (D : Patch) (hd : wide D) (n : ℕ) :
    excessAt a D n = (attenuation n*a.amp)^2 * memory a n := by
  rw [excessAt,readingAt,readingAt,firstSample (actualPass a),firstSample (controlPass a),
    projectSub,secondSample, outgoing _ _ _ _ hd (by intro e; simp [crossAxis,c19_reverse_coord])]
  norm_num [crossAxis,c19Coord]
  ring

/-- The first diagonal link still transports the launched component forward. -/
theorem forwardLink {a : Probe} {d : ℝ} {q : History} (s : Passage a d q) (n : ℕ) :
    0 < bracket (Carrier.amp q (n+2)) (Carrier.amp q (n+3)) (nose O n) 17 := by
  have h : 2*(n:ℤ) < depth (lead (nose O n)) := by
    rw [leadDepth,atDepth,show depth O = 0 by decide]; omega
  have z := (s.ahead _ _ h).2.2
  change 0 < dotR ((q (n+2)).chi (nose O n) 0) ((q (n+3)).chi (lead (nose O n)) 0) -
    dotR ((q (n+3)).chi (nose O n) 0) ((q (n+2)).chi (lead (nose O n)) 0)
  rw [z,← nextNose,s.atOrigin,s.atOrigin]
  simp [quiet,dotR,Complex.mul_re]
  have u := (rangeWeight n).1
  have v := (rangeWeight (n+1)).1
  nlinarith [mul_pos (mul_pos u v) (sq_pos_of_ne_zero a.lit)]

end DentOptics
