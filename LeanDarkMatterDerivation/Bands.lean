/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Volume

noncomputable section
namespace Dent.Spatial
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

def gain (n : ℕ) (i : Site) (t : ℝ) := -delta t ((mode n t).c i)
def fee (n : ℕ) (i : Site) (t : ℝ) := costs t (mode n t) (mode (n+1) t) i
def Q (n : ℕ) (i : Site) (t : ℝ) := charge (mode n t) (mode (n+1) t) i
def bottom (n r : ℕ) : ℤ :=
  if n = 6 then 80+1500*r else if n = 7 then 400+5600*r else 2000+17000*r
def top (n r : ℕ) : ℤ :=
  if n = 6 then 200+1700*r else if n = 7 then 550+6000*r else 2100+17700*r

def tot (u : Axis) (x y z : K) := u x + u y + u z
def sig (a b : Col) (x y z : K) :=
  tot a.u x y z * tot b.v x y z - tot a.v x y z * tot b.u x y z
def tri (f : Pair) (x y z : K) := f x y + f y z + f z x

def interval (n : ℕ) (a : Col) (x y z : K) : Prop :=
  let r := x.val+y.val+z.val
  bottom n r * 361^(12+n) < 1000000 * tri a.f x y z ∧
  1000000 * tri a.f x y z < top n r * 361^(12+n)

def test (x y z : K) : Prop :=
  0 < sig a1 a2 x y z ∧ 2 * sig a2 a3 x y z < sig a1 a2 x y z ∧
  0 < tri a3.f x y z ∧ interval 6 a6 x y z ∧ interval 7 a7 x y z ∧ interval 8 a8 x y z

set_option maxHeartbeats 600000 in
theorem inequalities (x y z : K) (hx : x.val ≤ 1) (hy : y.val ≤ 1) (hz : z.val ≤ 1) :
    test x y z := by
  have all : ∀ i j k : Fin 2, test (i.castLE (by decide : 2 ≤ 5)) (j.castLE (by decide : 2 ≤ 5))
      (k.castLE (by decide : 2 ≤ 5)) := by
    unfold test interval
    decide +kernel
  exact all ⟨x.val,by omega⟩ ⟨y.val,by omega⟩ ⟨z.val,by omega⟩

theorem at_site {i : Site} (hi : inside 1 i) : test (idx i 0) (idx i 1) (idx i 2) :=
  inequalities _ _ _ (limit_idx hi _) (limit_idx hi _) (limit_idx hi _)

theorem linkQ {n m r s : ℕ} {a b : Col} {i : Site}
    (h1 : holds (mode n 0) n r a) (h2 : holds (mode (n+1) 0) m s b)
    (e : inside r i) (g : inside s i) :
    Q n i 0 = (sig a b (idx i 0) (idx i 1) (idx i 2) : ℝ) := by
  obtain ⟨u,v,_⟩ := h1 i e
  obtain ⟨w,z,_⟩ := h2 i g
  simp [Q,charge,Complex.mul_im,u,v,w,z,sig,tot,line]
  ring

attribute [local irreducible] mode sig

theorem initial_flux {i : Site} (hi : inside 1 i) :
    0 < Q 1 i 0 ∧ 2 * Q 2 i 0 < Q 1 i 0 ∧ 0 < gain 3 i 0 := by
  obtain ⟨a,b,c,_⟩ := at_site hi
  rw [linkQ m1 m2 (inc hi (by decide)) (inc hi (by decide)),
      linkQ m2 m3 (inc hi (by decide)) (inc hi (by decide))]
  refine ⟨by exact_mod_cast a,by exact_mod_cast b,?_⟩
  have w := (m3 i (inc hi (by decide))).2.2
  have e : (0:ℝ) < pairs a3.f i := by exact_mod_cast (show 0 < pairs a3.f i from c)
  norm_num [gain,delta]
  linarith only [w,e]

theorem coeff (n : ℕ) {r : ℕ} {a : Col} {i : Site}
    (w : holds (mode n 0) n r a) (hi : inside r i)
    (hh : interval n a (idx i 0) (idx i 1) (idx i 2)) :
    bottom n (rank i) * (361:ℝ)^12 < 1000000 * gain n i 0 ∧
    1000000 * gain n i 0 < top n (rank i) * (361:ℝ)^12 := by
  have e : 361^n * gain n i 0 = (pairs a.f i:ℝ) := by
    have t := (w i hi).2.2
    simp only [gain,delta,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
    linarith only [t]
  have v : bottom n (rank i) * (361:ℝ)^(12+n) < 1000000 * (pairs a.f i:ℝ) ∧
      1000000 * (pairs a.f i:ℝ) < top n (rank i) * (361:ℝ)^(12+n) := by
    exact_mod_cast (show bottom n (rank i) * (361:ℤ)^(12+n) < 1000000 * pairs a.f i ∧
      1000000 * pairs a.f i < top n (rank i) * (361:ℤ)^(12+n) from hh)
  rw [← e,pow_add] at v
  have pos : (0:ℝ) < 361^n := by positivity
  constructor <;> apply lt_of_mul_lt_mul_right _ pos.le <;> linarith only [v.1,v.2]

end Dent.Spatial
