import DentBridge
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

def wide (D : Patch) := ∀ i ∈ strip, i ∈ D ∧ ∀ d, nb i d ∈ D

theorem existsWide : wide (expand strip) := by
  intro i hi
  exact ⟨Finset.mem_union_left _ hi, fun d => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩)⟩

theorem noSpring (A : Axis) (a : ℝ) {D : Patch} (hd : wide D) :
    projection A D (front a) (fun i => bonds i (front a)) = 0 := by
  rw [projection, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  simp only [← Finset.mul_sum,bracket,springBracket,shearInside]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro e _
  split
  · rfl
  next h =>
    have v : i ∉ strip := fun hi => h ((hd i hi).2 e)
    have u : nb i e ∉ strip := fun hi => h (hd _ hi).1
    simp [shear,front,v,u,dotR]

theorem flipProjection (A : Axis) (D : Patch) (x y : Layer) :
    projection A D x y = -projection A D y x := by
  simp only [projection, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
  unfold bracket
  ring

theorem backTwice (d : C19Neighbor) : c19Reverse (c19Reverse d) = d := LeanDirac.c19_reverse_involutive d

theorem pointProjection (A : Axis) (D : Patch) (p : CubicSite) (a : ℝ) (b : ℂ)
    (hp : p ∈ D) (hd : wide D)
    (rev : ∀ d, A (c19Reverse d) = -A d) :
    projection A D (front a) (spot p b) =
      ∑ d, -(2*beamWeight A d) * dotR b (front a (nb p d)) := by
  let x := front a
  have head (d : C19Neighbor) :
      (∑ i ∈ D, dotR (x i) (spot p b (nb i d))) =
      dotR b (x (nb p (c19Reverse d))) := by
    have eq (i) : nb i d = p ↔ i = nb p (c19Reverse d) := by
      constructor
      · rintro rfl; rw [reverseSite]
      · rintro rfl
        simpa only [backTwice] using reverseSite p (c19Reverse d)
    rw [Finset.sum_eq_single (nb p (c19Reverse d))]
    · simp [spot,eq,realSwap (x _)]
    · intro i _ hi; simp [spot,eq,hi,dotR]
    · intro hi
      have off : nb p (c19Reverse d) ∉ strip := fun h => hi (hd _ h).1
      simp [x,front,off,dotR]
  have tail (d : C19Neighbor) :
      (∑ i ∈ D, dotR (spot p b i) (x (nb i d))) = dotR b (x (nb p d)) := by
    rw [Finset.sum_eq_single_of_mem p hp]
    · simp [spot]
    · intro i _ hi; simp [spot,hi,dotR]
  change projection A D x _ = _
  rw [projection,Finset.sum_comm]
  simp only [bracket,← Finset.mul_sum,Finset.sum_sub_distrib,head,tail,mul_sub]
  let flip : Equiv.Perm C19Neighbor :=
    ⟨c19Reverse,c19Reverse,backTwice,backTwice⟩
  conv_lhs => lhs; rw [← Equiv.sum_comp flip]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [flip,Equiv.coe_fn_mk,beamWeight,rev,weightBack,backTwice,x]
  ring

theorem incoming (A : Axis) (D : Patch) (a : Probe)
    (hd : wide D) (rev : ∀ d, A (c19Reverse d) = -A d) :
    projection A D (spot rear (backAmp a)) (front a.amp) = A 17 * (backAmp a).re * a.amp / 2 := by
  have hp : rear ∈ D := (hd R (by simp [strip])).2 14
  rw [flipProjection,pointProjection A D rear a.amp (backAmp a) hp hd rev,Finset.sum_eq_single 17]
  · norm_num [front,(fromRear 17).mpr rfl,beamWeight,c19Weight,dotR,Complex.mul_re]
    ring
  · intro d _ h
    simp [front,fromRear,h,dotR]
  · simp

theorem outgoing (A : Axis) (D : Patch) (a b : ℝ)
    (hd : wide D) (rev : ∀ d, A (c19Reverse d) = -A d) :
    projection A D (front a) (spot O b) = -(A 0) * a*b := by
  have hp : O ∈ D := (hd O (by simp [strip])).1
  rw [pointProjection A D O a b hp hd rev,Finset.sum_eq_single 0]
  · norm_num [front,(fromOrigin 0).mpr rfl,beamWeight,c19Weight,dotR,Complex.mul_re]
    ring
  · intro d _ h
    simp [front,fromOrigin,h,dotR]
  · simp

end DentOptics
