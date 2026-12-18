import DentWake
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


theorem wakeEnergy (a : Probe) (i : CubicSite) (hi : depth i = 1) :
    Carrier.energy (actual a) 2 i - Carrier.energy (comparison a) 2 i =
    ∑ e, if nb i e = O then c19Weight e * residue a else 0 := by
  have h : i ≠ O := by intro k; subst i; exact absurd hi (by decide)
  have l (j : CubicSite) : Carrier.amp (actual a) 2 j = front a.amp j := by
    rw [Carrier.amp,(actualPass a).hit]; rfl
  have r (j : CubicSite) : Carrier.amp (comparison a) 2 j = front a.amp j := by
    rw [Carrier.amp,(controlPass a).hit]; rfl
  have z : front a.amp i = 0 := by
    have t : i ∉ strip := fun e => by have := stripZero _ e; omega
    simp [front,t]
  simp only [Carrier.energy,l,r,equalOff a i h,z,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases k : nb i e = O
  · simp [Carrier.linkEnergy,k,residue]
    ring
  · simp [equalOff _ _ k,k]

def wakeShift (a : Probe) (D : Patch) :=
  ∑ i ∈ D, if depth i = 1 then (1 - (i 0:ℝ)) *
    (Carrier.energy (actual a) 2 i - Carrier.energy (comparison a) 2 i) else 0

theorem wakeLaw (a : Probe) (D : Patch) (hd : wide D) : wakeShift a D = 8 * residue a := by
  let f := fun (i : CubicSite) (e : C19Neighbor) =>
    if depth i = 1 ∧ nb i e = O then (1 - (i 0:ℝ)) * (c19Weight e * residue a) else 0
  have inner (i : CubicSite) :
      (if depth i = 1 then (1 - (i 0:ℝ)) *
        (Carrier.energy (actual a) 2 i - Carrier.energy (comparison a) 2 i) else 0) =
      ∑ e : C19Neighbor, f i e := by
    by_cases hi : depth i = 1
    · simp [f,hi,wakeEnergy a i hi,Finset.mul_sum]
    · simp [f,hi]
  have col (e : C19Neighbor) : (∑ i ∈ D, f i e) = f (nb O (c19Reverse e)) e := by
    rw [Finset.sum_eq_single (nb O (c19Reverse e))]
    · intro i _ ne
      have h : nb i e ≠ O := by intro k; apply ne; rw [← k,reverseSite]
      simp [f,h]
    · intro h; exact (h ((hd O (by simp [strip])).2 _)).elim
  simp only [wakeShift,inner]
  rw [Finset.sum_comm]
  simp only [col]
  have b (e : C19Neighbor) : nb (nb O (c19Reverse e)) e = O := by
    simpa only [backTwice] using reverseSite O (c19Reverse e)
  simp only [f,b,and_true]
  let count : C19Neighbor → ℤ := fun e =>
    if depth (nb O (c19Reverse e)) = 1 then
      (1 - nb O (c19Reverse e) 0) * (if e.val < 6 then 2 else 1) else 0
  have sum : ∑ e, count e = 8 := by
    simp only [C19Neighbor,Fin.sum_univ_succ]
    decide
  rw [← show (∑ e, (count e:ℝ)) = 8 by exact_mod_cast sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  unfold count
  by_cases j : depth (nb O (c19Reverse e)) = 1 <;> by_cases k : e.val < 6 <;>
    simp [j,k,c19Weight]
  ring

end DentOptics
