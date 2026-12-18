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

def depthCoeff (n : ℕ) (i : Site) (t : ℝ) := -delta t ((series n t).c i)
theorem newms (n) : Smooth (series n) := continuous_solution _ _ n
theorem newgain_cont (n i) : Continuous (depthCoeff n i) := by
  have a := (newms n i).2
  unfold depthCoeff delta
  fun_prop

theorem newd_eq (n i t) : deficit (track t n) i = t^2 * depthCoeff n i t :=
  scale_deficit t _ _

def focusCoeffAt (n : ℕ) (i : CubicSite) (r t : ℝ) :=
  -Dent.wt ((series n t).p i) +
    3/19^8 * depthCoeff n i t * polynomial (r^2) (r^2-t^2*depthCoeff n i t)

theorem focusScaledIndex (n : ℕ) (i : CubicSite) (r t : ℝ) :
    index (track t n) i r = -(3*(r^2)^5/19^8) + t^2 * focusCoeffAt n i r t := by
  have z : Dent.wt ((track t n).p i) = t^2 * Dent.wt ((series n t).p i) := by
    simp only [track,encode,wt_scale]
  rw [index,newd_eq,z,focusCoeffAt,polynomial]
  ring

theorem focusContinuousAtSite (n : ℕ) (i : CubicSite) (r : ℝ) :
    Continuous (focusCoeffAt n i r) := by
  have w := (newms n i).1
  have g := newgain_cont n i
  unfold focusCoeffAt polynomial
  fun_prop


def focusValue (n : ℕ) (i : CubicSite) (t : ℝ) :=
  focusCoeffAt (n+1) i (attenuation n) t

theorem focusAtZero {n r : ℕ} {a : Col} (w : holds (series (n+1) 0) (n+1) r a)
    (i : CubicSite) (h : inside r i) :
    focusValue n i 0 =
    -((line a.u i:ℝ)^2 + (line a.v i:ℝ)^2) +
      15/19^8 * ((pairs a.f i:ℝ) / 361^(n+1)) * (2/361:ℝ)^(8*n) := by
  obtain ⟨u,v,z⟩ := w i h
  have e : depthCoeff (n+1) i 0 = (pairs a.f i:ℝ) / 361^(n+1) := by
    apply (eq_div_iff (by positivity)).mpr
    simp only [depthCoeff,delta,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
    linarith only [z]
  simp only [focusValue,focusCoeffAt,polynomial,e,Dent.wt,Complex.normSq_apply,u,v,
    attenuation,stepRatio,mul_comm 8 n,pow_mul]
  ring

def focusColumn : ℕ → Col
  | 0 => w1
  | 1 => w2
  | 2 => w3
  | 3 => w4
  | 4 => w5
  | 5 => w6
  | 6 => w7
  | 7 => w8
  | 8 => w9
  | 9 => w10
  | 10 => w11
  | 11 => w12
  | 12 => w13
  | 13 => w14
  | 14 => w15
  | 15 => w16
  | 16 => w17
  | 17 => w18
  | 18 => w19
  | 19 => w20
  | 20 => w21
  | 21 => w22
  | 22 => w23
  | 23 => w24
  | 24 => w25
  | 25 => w26
  | 26 => w27
  | 27 => w28
  | 28 => w29
  | 29 => w30
  | 30 => w31
  | 31 => w32
  | 32 => w33
  | 33 => w34
  | 34 => w35
  | 35 => w36
  | _ => w37

theorem focusCertified (n : ℕ) (h : n ≤ 36) :
    holds (series (n+1) 0) (n+1) (40-n) (focusColumn n) := by
  interval_cases n
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37

def focusCode (n : ℕ) (i : CubicSite) : ℤ :=
  let c := focusColumn n;
  -((line c.u i)^2 + (line c.v i)^2) * denom n + 15 * pairs c.f i * 2^(8*n)


theorem focusEncodeValue (n : ℕ) (i : CubicSite) (h : n ≤ 36) (hi : inside (40-n) i) :
    (denom n:ℝ) * focusValue n i 0 = focusCode n i := by
  rw [focusAtZero (focusCertified n h) i hi]
  unfold focusCode denom
  push_cast
  rw [div_pow]
  field_simp
  ring

def focusSplitAt (p : ℤ) (n : ℕ) (t : ℝ) :=
  focusValue n (point (p+n)) t - focusValue n (flip (point (p+n))) t
def focusSignedCode (p : ℤ) (n : ℕ) :=
  focusCode n (point (p+n)) - focusCode n (flip (point (p+n)))

theorem focusEncodeSplit (m n : ℕ) (hm : m ≤ 36) (hn : n ≤ m) :
    (denom n:ℝ) * focusSplitAt (-(m:ℤ)) n 0 = focusSignedCode (-(m:ℤ)) n := by
  have l : inside (40-n) (point (-(m:ℤ)+n)) := by
    intro k; fin_cases k <;> simp [point,abs_le] <;> omega
  have r : inside (40-n) (flip (point (-(m:ℤ)+n))) := by
    intro k; fin_cases k <;> simp [point,flip,abs_le] <;> omega
  rw [focusSplitAt,mul_sub,focusEncodeValue _ _ (by omega) l,focusEncodeValue _ _ (by omega) r,
    focusSignedCode,Int.cast_sub]

def focusRunning (p : ℤ) (m : ℕ) (t : ℝ) :=
  ∑ n ∈ Finset.range (m+1), focusSplitAt p n t

def focusAccumulated (p : ℤ) : ℕ → ℤ
  | 0 => focusSignedCode p 0
  | n+1 => 361^9 * focusAccumulated p n + focusSignedCode p (n+1)

theorem focusEncodeRun (m k : ℕ) (hm : m ≤ 36) (hk : k ≤ m) :
    (denom k:ℝ) * focusRunning (-(m:ℤ)) k 0 = focusAccumulated (-(m:ℤ)) k := by
  induction k with
  | zero => simpa [focusRunning,focusAccumulated] using focusEncodeSplit m 0 hm hk
  | succ k ih =>
    have d : (denom (k+1):ℝ) = 361^9 * (denom k:ℝ) := by
      unfold denom; push_cast; rw [Nat.mul_succ,pow_add (361:ℝ) (8*k) 8,pow_succ (361:ℝ) (k+1)]; ring
    rw [focusRunning,Finset.sum_range_succ,mul_add,focusEncodeSplit m (k+1) hm hk,focusAccumulated,
      Int.cast_add,Int.cast_mul,← ih (by omega)]
    unfold focusRunning
    rw [d,mul_assoc]; norm_num


end Center
end Delay
end DentOptics
