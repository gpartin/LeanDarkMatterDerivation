import DentFront
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

variable {a : Probe} {d : ℝ} {q : History}

def contrastAt (a : Probe) (n : ℕ) : Layer :=
  fun i => (actual a (n+2)).chi i 0 - (comparison a (n+2)).chi i 0

theorem differenceBonds (i : CubicSite) (x y : Layer) :
    bonds i x - bonds i y = bonds i (fun j => x j-y j) := by
  simp only [bonds,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Passage.advanceAt (s : Passage a d q) (n : ℕ) (i : CubicSite) :
    (q (n+3)).chi i 0 =
      2*(q (n+2)).chi i 0 - (q (n+1)).chi i 0 +
      (Wave.tick:ℂ)^2*(Carrier.forcing (q (n+2)) i +
        2*bonds i (fun l => (q (n+2)).chi l 0)) := by
  rw [forced s.free (n+1)]
  simp only [advance,advanceRow,Carrier.kickSplit]

theorem evenFront (a : Probe) (n : ℕ) (i : CubicSite)
    (hi : 2*(n:ℤ)-2 < depth i) : contrastAt a n i = 0 := by
  induction n generalizing i with
  | zero =>
    rw [contrastAt,Nat.zero_add,(actualPass a).hit,(controlPass a).hit]

    change front a.amp i - front a.amp i = _; rw [sub_self]
  | succ n ih =>
    have w := actualPass a
    have c := controlPass a
    have p := w.ahead n i (by omega)
    have t := c.ahead n i (by omega)
    have h (e) : contrastAt a n (nb i e) = 0 :=
      ih _ (by rw [stepDepth]; have := bounds e; omega)
    have z : bonds i (contrastAt a n) = 0 := by simp [bonds,h,ih i (by omega)]
    have B : bonds i (fun l => (actual a (n+2)).chi l 0) =
        bonds i (fun l => (comparison a (n+2)).chi l 0) :=
      sub_eq_zero.mp ((differenceBonds _ _ _).trans z)
    rw [contrastAt,w.advanceAt n,c.advanceAt n,emptyForce _ _ p.2.1,emptyForce _ _ t.2.1,
      p.1.2,p.2.2,t.1.2,t.2.2,B,sub_self]

theorem oneLate (a : Probe) (n : ℕ) (i : CubicSite) (hi : depth i = 2*(n:ℤ)) :
    bonds i (contrastAt a n) =
      match n with
      | 0 => 0
      | m+1 => contrastAt a (m+1) (back i) := by
  cases n with
  | zero =>
    have h (j) : contrastAt a 0 j = 0 := by
      rw [contrastAt,Nat.zero_add,(actualPass a).hit,(controlPass a).hit]

      change front a.amp j - front a.amp j = _; rw [sub_self]
    simp [bonds,h]
  | succ m =>
    have z := evenFront a (m+1) i (by omega)
    rw [lastBond i _ (fun e ne => by
      rw [z]; exact evenFront a _ _ (by rw [stepDepth]; have := (bounds e).2.2 ne; omega)),z,sub_zero]

theorem previousEqual (a : Probe) (n : ℕ) (i : CubicSite) (hi : depth i = 2*(n:ℤ)) :
    (actual a (n+1)).chi i = (comparison a (n+1)).chi i := by
  cases n with
  | zero => rfl
  | succ m =>
    exact ((actualPass a).ahead m i (by omega)).2.2.trans
      ((controlPass a).ahead m i (by omega)).2.2.symm

def driveDiff (a : Probe) (n : ℕ) (i : CubicSite) :=
  Carrier.forcing (actual a (n+2)) i - Carrier.forcing (comparison a (n+2)) i

theorem lagStep (a : Probe) (n : ℕ) (i : CubicSite) (hi : depth i = 2*(n:ℤ)) :
    contrastAt a (n+1) i =
      (Wave.tick:ℂ)^2 * driveDiff a n i + (stepRatio:ℂ)*bonds i (contrastAt a n) := by
  have z := sub_eq_zero.mp (evenFront a n i (by omega))
  rw [contrastAt,(actualPass a).advanceAt n,(controlPass a).advanceAt n,previousEqual a n i hi,z]
  unfold driveDiff contrastAt
  rw [← differenceBonds]
  norm_num [stepRatio,show Wave.tick = 1/19 by rfl]
  ring

end DentOptics
