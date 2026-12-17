/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Volume

noncomputable section
namespace Dent.Spatial
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction Dent.Late
open scoped BigOperators ComplexConjugate Topology
open Filter

/-- No leading-order Ψ in the observed cube or its incident bonds. -/
theorem blank {n r : ℕ} {a : Col} {i : Site} (hi : inside 2 i)
    (le : 2 ≤ r) (m : holds (mode n 0) n r a)
    (e : ∀ j : K, j.val ≤ 2 → a.u j = 0 ∧ a.v j = 0) :
    (mode n 0).p i = 0 := by
  obtain ⟨x,y,_⟩ := m i (inc hi le)
  have b (k) := e _ (close_idx hi k)
  apply Complex.ext <;> simp [x,y,line,(b _).1,(b _).2]

theorem void6 {i} (hi : inside 2 i) : (mode 6 0).p i = 0 :=
  blank hi (by decide : 2 ≤ 6) m6 (by decide)
theorem void7 {i} (hi : inside 2 i) : (mode 7 0).p i = 0 :=
  blank hi (by decide : 2 ≤ 5) m7 (by decide)
theorem void8 {i} (hi : inside 2 i) : (mode 8 0).p i = 0 :=
  blank hi (by decide : 2 ≤ 4) m8 (by decide)

theorem void9 {i} (hi : inside 1 i) : (mode 9 0).p i = 0 := by
  have e : mode 9 0 = advance 0 (mode 7 0) (mode 8 0) := by simp only [mode,solution]
  have z : lap (product 0 (mode 8 0)) i = 0 := by
    rw [mean_lap]
    simp [product,void8 (inc hi (by decide)),fun d => void8 (outer hi d)]
  rw [e]
  simp [advance,rowP,z,void7 (inc hi (by decide)),void8 (inc hi (by decide))]

theorem silence {i} (hi : inside 1 i) :
    costs 0 (mode 6 0) (mode 7 0) i = 0 ∧
    costs 0 (mode 7 0) (mode 8 0) i = 0 ∧
    costs 0 (mode 8 0) (mode 9 0) i = 0 :=
  ⟨empty_costs (void6 (inc hi (by decide))) (void7 (inc hi (by decide))) (fun d => void6 (outer hi d)),
   empty_costs (void7 (inc hi (by decide))) (void8 (inc hi (by decide))) (fun d => void7 (outer hi d)),
   empty_costs (void8 (inc hi (by decide))) (void9 hi) (fun d => void8 (outer hi d))⟩

end Dent.Spatial
