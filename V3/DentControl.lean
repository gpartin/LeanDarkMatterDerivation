import DentSymmetry
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

theorem ignoreOutside (a : ℝ) (D E : Patch) (h : wide D) (le : D ⊆ E) (y : Layer) :
    projection crossAxis D (front a) y = projection crossAxis E (front a) y := by
  apply Finset.sum_subset le
  intro i _ off
  have u : i ∉ strip := fun hi => off (h i hi).1
  apply Finset.sum_eq_zero
  intro e _
  have v : nb i e ∉ strip := by
    intro t
    have g := (h _ t).2 (c19Reverse e)
    exact off (reverseSite i e ▸ g)
  simp [front,bracket,u,v,dotR]

theorem symmetricZero (a : ℝ) (D : Patch) (h : wide D) (y : Layer)
    (hy : ∀ i, y (reflectX i) = y i) : projection crossAxis D (front a) y = 0 := by
  let E := D ∪ D.image reflectX
  rw [ignoreOutside a D E h Finset.subset_union_left y, projection]
  have closed (i) (hi : i ∈ E) : reflectX i ∈ E := by
    rcases Finset.mem_union.mp hi with l|r
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ l)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp r
    rw [twiceX]
    exact Finset.mem_union_left _ hj
  apply eq_zero_of_neg_eq
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_bij' (fun i _ => reflectX i) (fun i _ => reflectX i)
    closed closed (fun i _ => twiceX i) (fun i _ => twiceX i)
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv turnEquiv
  intro e
  have f : crossAxis (turnEquiv e) = -crossAxis e := by
    have z : ∀ u, c19Coord 0 (turnEquiv u) = -c19Coord 0 u := by decide
    simp [crossAxis,z]
  simp only [beamWeight,f,preserveWeight,bracket,reflectedLink,hy,front,reflectRow]
  ring

theorem neutralControl (a : Probe) (D : Patch) (hd : wide D) (n : ℕ) :
    readingAt D (comparison a) n = 0 := by
  rw [readingAt,firstSample (controlPass a)]
  apply symmetricZero _ D hd
  intro i
  by_cases h : depth i = 0
  · simp only [planeSample,reflectDepth,h,ite_true,reflectNose]
    exact flatMirror a (n+1) (nose i n) (by rw [atDepth,h]; omega)
  · simp [planeSample,reflectDepth,h]

theorem actualReading (a : Probe) (D : Patch) (hd : wide D) (n : ℕ) :
    readingAt D (actual a) n = (attenuation n*a.amp)^2 * memory a n := by
  simpa only [excessAt,neutralControl a D hd n,sub_zero] using planeLaw a D hd n

end DentOptics
