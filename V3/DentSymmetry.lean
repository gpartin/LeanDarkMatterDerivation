import DentPlane
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


def reflectX (i : CubicSite) : CubicSite := ![2-i 0,i 1,i 2]
def turnX (d : C19Neighbor) : C19Neighbor :=
  ![1,0,2,3,4,5,8,9,6,7,12,13,10,11,14,15,16,17] d
def turnEquiv : Equiv.Perm C19Neighbor :=
  ⟨turnX,turnX,by intro d; exact (show ∀ e, turnX (turnX e) = e by decide) d,
    by intro d; exact (show ∀ e, turnX (turnX e) = e by decide) d⟩

theorem preserveWeight (e : C19Neighbor) : c19Weight (turnEquiv e) = c19Weight e := by
  have k : ∀ d, (turnEquiv d).val < 6 ↔ d.val < 6 := by decide
  simp only [c19Weight,k]

theorem twiceX (i : CubicSite) : reflectX (reflectX i) = i := by
  funext k; fin_cases k <;> simp [reflectX]

theorem reflectDepth (i : CubicSite) : depth (reflectX i) = depth i := rfl

theorem reflectedLink (i : CubicSite) (e : C19Neighbor) :
    nb (reflectX i) (turnEquiv e) = reflectX (nb i e) := by
  have h : ∀ d, c19Coord 0 (turnEquiv d) = -c19Coord 0 d ∧
      c19Coord 1 (turnEquiv d) = c19Coord 1 d ∧ c19Coord 2 (turnEquiv d) = c19Coord 2 d := by decide
  funext k
  fin_cases k <;> simp [reflectX,nb,infiniteGeometry,(h e).1,(h e).2.1,(h e).2.2]
  ring

theorem reflectRow (i : CubicSite) : reflectX i ∈ strip ↔ i ∈ strip := by
  have w (j) : reflectX i = j ↔ i = reflectX j := by
    constructor <;> intro e
    · rw [← e,twiceX]
    · rw [e,twiceX]
  simp only [strip,Finset.mem_insert,Finset.mem_singleton,w,
    show reflectX O = far by decide,show reflectX R = R by decide,show reflectX far = O by decide]
  tauto

theorem reflectNose (i : CubicSite) (n : ℕ) :
    nose (reflectX i) n = reflectX (nose i n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nextNose,nextNose,ih]
    exact reflectedLink _ 17

theorem planeFull (n : ℕ) (i : CubicSite) (hi : depth i = 2*(n:ℤ)) :
    ∃ j, depth j = 0 ∧ nose j n = i := by
  induction n generalizing i with
  | zero => exact ⟨i,by omega,rfl⟩
  | succ n ih =>
    obtain ⟨j,u,v⟩ := ih (back i) (by rw [retreat]; omega)
    exact ⟨j,u,by rw [nextNose,v,wind]⟩

theorem baseSymmetry (a : Probe) (i : CubicSite) :
    (snapshot a (baseDrop a)).chi (reflectX i) = (snapshot a (baseDrop a)).chi i := by
  have uniform (j) : (snapshot a (baseDrop a)).chi j = ![front a.amp j,0,background a j] := by
    by_cases b : j = O
    · subst j; simp [snapshot,layer,background,baseDrop,strip]
    · simp [snapshot,layer,b]
  rw [uniform,uniform i]
  simp [front,background,reflectRow]

theorem clearSide (a : Probe) (n : ℕ) (i : CubicSite) (h : 2*(n:ℤ) ≤ depth i) :
    (comparison a (n+2)).psi i = c3Zero ∧
    (comparison a (n+2)).psi (reflectX i) = c3Zero ∧
    (comparison a (n+2)).chi (reflectX i) = (comparison a (n+2)).chi i := by
  rcases h.eq_or_lt with he|h
  · obtain ⟨j,u,rfl⟩ := planeFull n i he.symm
    rw [← reflectNose]
    have t := (controlPass a).tip n j u
    have v := (controlPass a).tip n (reflectX j) u
    refine ⟨t.1,v.1,?_⟩
    funext k; rw [v.2,t.2,baseSymmetry]
  · have x := ((controlPass a).ahead n i h).2
    have y := ((controlPass a).ahead n (reflectX i) h).2
    exact ⟨x.1,y.1,y.2.trans x.2.symm⟩

theorem flatMirror (a : Probe) (n : ℕ) (i : CubicSite) (h : 2*(n:ℤ)-2 ≤ depth i) :
    (comparison a (n+2)).chi (reflectX i) 0 = (comparison a (n+2)).chi i 0 := by
  induction n generalizing i with
  | zero => rw [Nat.zero_add,(controlPass a).hit,baseSymmetry]
  | succ n ih =>
    obtain ⟨p,r,c⟩ := clearSide a n i (by omega)
    have old : (comparison a (n+1)).chi (reflectX i) 0 = (comparison a (n+1)).chi i 0 := by
      cases n with
      | zero =>
        have f : reflectX i = rear ↔ i = rear := by
          constructor
          · intro e; rw [← twiceX i,e]; decide
          · rintro rfl; decide
        simp [(controlPass a).prev,incident,spot,f]
      | succ m => rw [(clearSide a m i (by omega)).2.2]
    let x := fun j => (comparison a (n+2)).chi j 0
    have z : bonds (reflectX i) x = bonds i x := by
      unfold bonds
      conv_lhs => rw [← Equiv.sum_comp turnEquiv]
      refine Finset.sum_congr rfl fun e _ => ?_
      have eq := ih (nb i e) (by rw [stepDepth]; have := bounds e; omega)
      simp only [preserveWeight,reflectedLink,x,c,eq]
    rw [(controlPass a).advanceAt n, (controlPass a).advanceAt n,emptyForce _ _ r,
      emptyForce _ _ p,c,old,z]

end DentOptics
