/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Tag

noncomputable section
namespace Dent.Point
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

def depth (n : ℕ) (i : Site) (t : ℝ) := -delta t ((jet n t).c i)
def tagAt (n : ℕ) (i : Site) (t : ℝ) := charge (jet n t) (jet (n+1) t) i
theorem smoothJet (n) : Smooth (jet n) := continuous_solution _ _ _
theorem tagCont (n i) : Continuous (tagAt n i) := by
  have c := (smoothJet n i).1
  have d := (smoothJet (n+1) i).1
  unfold tagAt charge
  fun_prop
theorem depthCont (n i) : Continuous (depth n i) := by
  have c := (smoothJet n i).2
  unfold depth delta
  fun_prop
theorem tagZero (n i) : tagAt n i 0 = q0 n i := by
  simp [tagAt,q0,u,v,charge,Complex.mul_im]; ring
theorem depthZero (n i) : depth n i 0 = D n i := by simp [depth,delta,D]
theorem scaleQ (t n i) : charge (pulse t n) (pulse t (n+1)) i = t^2*tagAt n i t :=
  scale_charge _ _ _ _
theorem scaleD (t n i) : deficit (pulse t n) i = t^2*depth n i t :=
  scale_deficit _ _ _

theorem firstCharge (t) : charge (pulse t 0) (pulse t 1) O = t^2 ∧
    charge (pulse t 1) (pulse t 2) O = t^2 := by
  have b := balance h (pulse t 0) (pulse t 1) O
  rw [← next t 0] at b
  have z (d) : outflux h (pulse t 1) O d = 0 := by
    simp [outflux,area,(alone t (face0 d)).2.1]
  have p : charge (pulse t 0) (pulse t 1) O = t^2 := by
    simp [pulse,jet,solution,encode,seed,charge,Complex.mul_re,Complex.mul_im]; ring
  simp only [z,Finset.sum_const_zero,p] at b
  exact ⟨p,(sub_eq_zero.mp b).symm⟩

attribute [local irreducible] D Z E Y jet pulse q0 depth tagAt charge deficit

theorem lower {n i b} (e : b < D n i) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → b*t^2 < deficit (pulse t n) i := by
  rw [← depthZero] at e
  filter_upwards [rising (continuous_const (y := b)) (depthCont n i) e] with t p ht
  rw [scaleD,mul_comm b]
  exact mul_lt_mul_of_pos_left p (sq_pos_of_pos ht)

theorem upper {n i b} (e : D n i < b) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → deficit (pulse t n) i < b*t^2 := by
  rw [← depthZero] at e
  filter_upwards [rising (depthCont n i) (continuous_const (y := b)) e] with t p ht
  rw [scaleD,mul_comm b]
  exact mul_lt_mul_of_pos_left p (sq_pos_of_pos ht)

theorem retains {n i b} (e : b < q0 n i) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → b*t^2 < charge (pulse t n) (pulse t (n+1)) i := by
  rw [← tagZero] at e
  filter_upwards [rising (continuous_const (y := b)) (tagCont n i) e] with t p ht
  rw [scaleQ,mul_comm b]
  exact mul_lt_mul_of_pos_left p (sq_pos_of_pos ht)

theorem farther : 0 < q0 3 (tip 2) := by
  have h : tip 2 ≠ O := by intro e; have x := congrFun e 0; norm_num [tip,O] at x
  have z : Y (tip 2) = 0 := by
    have e (d : C19Neighbor) : nb (tip 2) d ≠ O := by
      have b : ∀ k : C19Neighbor, -1 ≤ c19Coord 0 k := by decide
      intro he
      have c := congrFun he 0
      change (2:ℤ) + c19Coord 0 d = 0 at c
      have := b d
      omega
    simp [Y,N,X,e]
  have b := Nmass Y (tip 2) 6 fun j => (yb j).1
  rw [incoming 1,y_at (tip 1) 6 (by rw [incoming 0]; funext j; fin_cases j <;> rfl),
      show c19Weight 6 = 1 by norm_num [c19Weight]] at b
  have p : 0 < Z (tip 2) := by unfold Z T; rw [z]; linarith only [b]
  rw [q0,(third _).1,(third _).2,(fourth _).2,away h,z,show X (tip 2) = 0 by simp [X,h]]
  simpa using mul_pos p p

theorem outside3 (t : ℝ) {i : Site} (e : ¬ inside 2 i) :
    deficit (pulse t 3) i = 0 ∧ deficit (pulse t 4) i = 0 := by
  have p := cone t 2 i e
  have d (j) (hj : ¬ inside 1 j) : (pulse t 3).c j = 19 := by
    have b := cone t 1 j hj
    rw [next t 1]
    apply untouched b.1 b.2
    intro k
    have r : ¬ inside 0 (nb j k) := fun f => hj (by
      have q := outer f (c19Reverse k)
      unfold nb at q
      rwa [infiniteGeometry.neighbor_reverse] at q)
    have z := cone t 0 _ r
    rw [next t 0]
    apply untouched z.1 z.2
    intro l
    simp [pulse,jet,solution,encode,seed,radius]
  have w : (pulse t 4).c i = 19 := by
    rw [next t 2]
    apply untouched p.1 p.2
    intro k
    apply d
    intro f
    have q := outer f (c19Reverse k)
    unfold nb at q
    rw [infiniteGeometry.neighbor_reverse] at q
    exact e q
  norm_num [deficit,p.2.2,w,wt,Complex.normSq_apply]

end Dent.Point
