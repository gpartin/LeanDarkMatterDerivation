/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Frontier

noncomputable section
namespace Dent.Inference.Region
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter V37WeakSourceBalance
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology


def slope3 := 4*D*300*h^2*cosine*dx

theorem signal_rate (m q) :
    HasDerivAt (signal m q) (2*h^2*m*cosine*dx) 0 := by
  let g := fun s => 2*h^2*m*shift q s
  have t : HasDerivAt g (2*h^2*m*dx) 0 := (dShift q).const_mul _
  have e : g 0 = 0 := by simp [g,shift0]
  have a := ((t.const_mul 2 |>.mul_const cosine).const_sub 1).add (t.pow 2)
  have j := (a.sqrt (by simp [e])).const_sub 1
  convert j using 1
  · rfl
  simp [e];ring

theorem rate3 (q) : HasDerivAt (fun s => enclosed ball (load3 q s)) slope3 0 := by
  simp_rw [enclosed3]
  convert (((signal_rate 2 q).const_mul 60).add ((signal_rate 1 q).const_mul 180)).const_mul
    (2*D) using 1
  unfold slope3;ring

theorem exact_range : 261 < slope3 ∧ slope3 < 262 := by
  norm_num [slope3,dx,cosine,b,K,h,D,bath,Stage2.slope,w]

theorem positive3 (q) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    261*s < enclosed ball (load3 q s) ∧ enclosed ball (load3 q s) < 262*s := by
  have e : enclosed ball (load3 q 0) = 0 := by simp [enclosed3,signal,shift0]
  have t := bounds (rate3 q) exact_range.1 exact_range.2
  simpa only [e,sub_zero] using t

def fromWave (y : ℕ → Slice) (i : Dent.Site) := 1-localClock y 2 i / localClock y 0 i

theorem read3 (q s : ℝ) (hs : 0 ≤ s) (live : ∀ i, (path q s 3).p i ≠ 0) :
    fromWave (path q s) = load3 q s := by
  funext i
  rw [fromWave,scalar_history q s i 2 (live i),scalar_history q s i 0 (material q s hs i),baseline]
  rfl

def extended (A : Patch) := A ∪ A.biUnion (fun i => Finset.univ.image (nb i))

theorem closed (A : Patch) (d : Deficit) (off : ∀ i, i ∉ A → d i = 0) :
    enclosed (extended A) d = 0 := by
  refine flat_cut _ _ fun i _ j ne => ?_
  have a : i ∉ A := fun h => ne (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,h, Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩))
  have b : nb i j ∉ A := fun h => ne (Finset.mem_union_left _ h)
  rw [off _ a,off _ b]

attribute [local irreducible] enclosed ball load3 path fromWave
theorem spread :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ MaterialReadout s ∧
      ∀ q, q = 5 ∨ q = -5 →
        enclosed ball (observed q s) = 0 ∧
        261*s < enclosed ball (fromWave (path q s)) ∧
        enclosed ball (fromWave (path q s)) < 262*s ∧
        enclosed (extended ball) (fromWave (path q s)) = 0 := by
  filter_upwards [material_window,positive3 5,positive3 (-5),self_mem_nhdsWithin] with s m a b p
  refine ⟨p,m,fun q sign => ?_⟩
  have live (i : Dent.Site) : (path q s 3).p i ≠ 0 := by
    intro e
    have k : 0 < charge (path q s 2) (path q s 3) i := m.turns q sign i 2
    simp [charge,e] at k
  rw [read3 q s (le_of_lt (show 0 < s from p)) live]
  have k : 261*s < enclosed ball (load3 q s) ∧ enclosed ball (load3 q s) < 262*s := by
    rcases sign with rfl|rfl
    · exact a
    · exact b
  exact ⟨before q s,k.1,k.2,closed ball _ (beyond q s)⟩

end Dent.Inference.Region
