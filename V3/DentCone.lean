import DentFront
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


/-- Cost of a transverse displacement relative to the centre of the strip. -/
def reach (i : CubicSite) := depth i + |1 - i 0|

theorem reachStep (i : CubicSite) (e : C19Neighbor) : reach i ≤ reach (nb i e) + 2 := by
  have h : ∀ d, |c19Coord 0 d| ≤ 2 + (c19Coord 1 d + c19Coord 2 d) := by decide
  have t := h e
  rw [reach,reach,stepDepth,show nb i e 0 = i 0 + c19Coord 0 e from rfl]
  simp only [abs_eq_max_neg] at t ⊢
  omega

variable {a : Probe} {d : ℝ} {q : History}

theorem Passage.outside (s : Passage a d q) (n : ℕ) (i : CubicSite)
    (hi : 2*(n:ℤ)+1 < reach i) : fresh (q (n+1)) i ∧ fresh (q (n+2)) i := by
  induction n generalizing i with
  | zero =>
    have u : i ≠ O := by intro e; subst i; have : reach O = 1 := (by decide); omega
    have b : i ≠ rear := by intro e; subst i; have : reach rear = -2 := (by decide); omega
    have c : i ∉ strip := by
      intro e
      have bnd : reach i ≤ 1 := by
        simp only [strip,Finset.mem_insert,Finset.mem_singleton] at e
        rcases e with rfl|rfl|rfl <;> decide
      omega
    rw [s.prev,s.hit]
    simp [fresh,incident,Dent.Sheets.fields,Dent.Sheets.xy,Dent.Dynamic.crest,
      show i ≠ Dent.O from u,spot,b,snapshot,layer,front,c,background,quiet]
    funext k
    fin_cases k <;> rfl
  | succ n ih =>
    have j := ih i (by omega)
    have k (e) := (ih (nb i e) (by have := reachStep i e; omega)).2
    obtain ⟨p,v⟩ := coldStep _ _ i j.1.2 j.1.1 j.2.2 j.2.1 (fun e => (k e).1)
    refine ⟨j.2,?_⟩
    rw [forced s.free (n+1)]
    refine ⟨p,?_⟩
    funext l
    rw [v]
    simp [bonds,fun e => (k e).2,j.2.2]


theorem Passage.supportBound (s : Passage a d q) (n : ℕ) (i : CubicSite)
    (h : Carrier.energy q (n+2) i ≠ 0) : reach i ≤ 2*(n:ℤ)+5 := by
  by_contra! b
  have c := s.outside (n+1) i (by omega)
  have k (e) := s.outside (n+1) (nb i e) (by have := reachStep i e; omega)
  apply h
  simp [Carrier.energy, Carrier.amp, Carrier.linkEnergy,c.1.2,c.2.2,
    fun e => (k e).1.2, fun e => (k e).2.2]

end DentOptics
