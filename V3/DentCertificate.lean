import DentRim
import DentOpticalScale
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

namespace Delay
open Dent.Spatial

open Dent.Late

def column : ℕ → Col
  | 0 => a1
  | 1 => a2
  | 2 => a3
  | 3 => a4
  | 4 => a5
  | 5 => a6
  | 6 => a7
  | _ => a8

theorem certified (n : ℕ) (h : n ≤ 7) :
    holds (mode (n+1) 0) (n+1) (11-n) (column n) := by
  interval_cases n
  · exact m1
  · exact m2
  · exact m3
  · exact m4
  · exact m5
  · exact m6
  · exact m7
  · exact m8

def denom (n : ℕ) : ℤ := 19^8 * 361^(n+1) * 361^(8*n)
def code (n : ℕ) (i : CubicSite) : ℤ :=
  let c := column n;
  -((line c.u i)^2 + (line c.v i)^2) * denom n + 15 * pairs c.f i * 2^(8*n)

theorem denomPos (n : ℕ) : 0 < (denom n:ℝ) := by unfold denom; positivity

theorem encodeValue (n : ℕ) (i : CubicSite) (h : n ≤ 7) (hi : inside (11-n) i) :
    (denom n:ℝ) * value n i 0 = code n i := by
  rw [atZero (certified n h) i hi]
  unfold code denom
  push_cast
  rw [div_pow]
  field_simp
  ring

def splitAt (p : ℤ) (n : ℕ) (t : ℝ) :=
  value n (point (p+n)) t - value n (flip (point (p+n))) t
def signedCode (p : ℤ) (n : ℕ) :=
  code n (point (p+n)) - code n (flip (point (p+n)))

theorem encodeSplit (m n : ℕ) (hm : m ≤ 7) (hn : n ≤ m) :
    (denom n:ℝ) * splitAt (-(m:ℤ)) n 0 = signedCode (-(m:ℤ)) n := by
  have l : inside (11-n) (point (-(m:ℤ)+n)) := by
    intro k; fin_cases k <;> simp [point,abs_le] <;> omega
  have r : inside (11-n) (flip (point (-(m:ℤ)+n))) := by
    intro k; fin_cases k <;> simp [point,flip,abs_le] <;> omega
  rw [splitAt,mul_sub,encodeValue _ _ (by omega) l,encodeValue _ _ (by omega) r,
    signedCode,Int.cast_sub]

def running (p : ℤ) (m : ℕ) (t : ℝ) :=
  ∑ n ∈ Finset.range (m+1), splitAt p n t

def accumulated (p : ℤ) : ℕ → ℤ
  | 0 => signedCode p 0
  | n+1 => 361^9 * accumulated p n + signedCode p (n+1)

theorem encodeRun (m k : ℕ) (hm : m ≤ 7) (hk : k ≤ m) :
    (denom k:ℝ) * running (-(m:ℤ)) k 0 = accumulated (-(m:ℤ)) k := by
  induction k with
  | zero => simpa [running,accumulated] using encodeSplit m 0 hm hk
  | succ k ih =>
    have d : (denom (k+1):ℝ) = 361^9 * (denom k:ℝ) := by
      unfold denom; push_cast; rw [Nat.mul_succ,pow_add (361:ℝ) (8*k) 8,pow_succ (361:ℝ) (k+1)]; ring
    rw [running,Finset.sum_range_succ,mul_add,encodeSplit m (k+1) hm hk,accumulated,
      Int.cast_add,Int.cast_mul,← ih (by omega)]
    unfold running
    rw [d,mul_assoc]; norm_num

end Delay
end DentOptics
