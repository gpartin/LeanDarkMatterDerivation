import DentSign
import LightDeflection.BrightPlane
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

/-- Unit transfer to the next diagonal plane. -/
def stepRatio : ℝ := 2/361
def attenuation (n : ℕ) := stepRatio^n
def quiet : C3 := ![0,0,19]

structure Passage (a : Probe) (d : ℝ) (q : History) : Prop where
  free : Stage1.FreelyEvolves Wave.tick q
  prev : q 1 = incident a
  hit : q 2 = snapshot a d

theorem actualPass (a : Probe) : Passage a depthDrop (actual a) :=
  ⟨freely _ _,rfl,wet a⟩

theorem controlPass (a : Probe) : Passage a (baseDrop a) (comparison a) :=
  ⟨freely _ _,rfl,dry a⟩

theorem stripZero (i : CubicSite) (h : i ∈ strip) : depth i = 0 := by
  simp only [strip,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> decide

theorem coldStep (x y : Q) (i : CubicSite) (old : x.chi i = quiet)
    (xp : x.psi i = c3Zero) (now : y.chi i = quiet) (z : y.psi i = c3Zero)
    (around : ∀ e, y.psi (nb i e) = c3Zero) :
    (advance Wave.tick x y).psi i = c3Zero ∧
    ∀ k, (advance Wave.tick x y).chi i k =
      quiet k + (stepRatio:ℂ) * bonds i (fun j => y.chi j k) := by
  have area0 (j) (p : y.psi j = c3Zero) : W y j = 0 := by
    funext l
    fin_cases l <;> simp [W,wedge,p,c3Zero]
  have w : lap (W y) i = 0 := by
    funext k
    change (∑ e, (c19Weight e:ℂ)*(W y i k - W y (nb i e) k)) = _
    simp [area0 i z,fun e => area0 _ (around e)]
  have l (k) : lap y.chi i k = - bonds i (fun j => y.chi j k) := by
    simp only [lap,scalarC19Laplacian,bonds,nb,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have dv : density quiet = 361 := by
    norm_num [quiet,density,Fin.sum_univ_succ,Complex.normSq_apply]
  constructor
  · funext k
    simp only [advance,advanceRow,w,z,now,xp]
    fin_cases k <;> simp [kickP,c3ScaleReal,c3Add,adj,c3Zero]
  · intro k
    simp only [advance,advanceRow,kickC,c3ScaleReal,c3Add,old,now,z,w,l,dv]
    fin_cases k <;> norm_num [c3Zero,density,Fin.sum_univ_succ,adj,stepRatio,show Wave.tick = 1/19 by rfl]
    <;> ring


theorem lastBond (i : CubicSite) (x : Layer) (h : ∀ e, e ≠ 14 → x (nb i e) = x i) :
    bonds i x = x (back i) - x i := by
  rw [bonds, Finset.sum_eq_single 14]
  · norm_num [back,c19Weight]
  · intro e _ he; simp [h e he]
  · simp

theorem unwind (i : CubicSite) : back (lead i) = i := reverseSite i 17
theorem wind (i : CubicSite) : lead (back i) = i := reverseSite i 14

variable {a : Probe} {d : ℝ} {q : History}

def fresh (x : Q) (i : CubicSite) : Prop := x.psi i = c3Zero ∧ x.chi i = quiet

theorem Passage.ahead (s : Passage a d q) (n : ℕ) (i : CubicSite)
    (hi : 2*(n:ℤ) < depth i) : fresh (q (n+1)) i ∧ fresh (q (n+2)) i := by
  induction n generalizing i with
  | zero =>
    have u : i ≠ O := by intro e; subst i; have : depth O = 0 := (by decide); omega
    have b : i ≠ rear := by intro e; subst i; have : depth rear = -2 := (by decide); omega
    have c : i ∉ strip := by intro e; have := stripZero _ e; omega
    rw [s.prev,s.hit]
    simp [fresh,incident,Dent.Sheets.fields,Dent.Sheets.xy,Dent.Dynamic.crest,
      show i ≠ Dent.O from u,spot,b,snapshot,layer,front,c,background,quiet]
    funext k
    fin_cases k <;> rfl
  | succ n ih =>
    have j := ih i (by omega)
    have k (e) := (ih (nb i e) (by rw [stepDepth]; have := bounds e; omega)).2
    obtain ⟨p,v⟩ := coldStep _ _ i j.1.2 j.1.1 j.2.2 j.2.1 (fun e => (k e).1)
    refine ⟨j.2,?_⟩
    rw [forced s.free (n+1)]
    refine ⟨p,?_⟩
    funext l
    rw [v]
    simp [bonds,fun e => (k e).2,j.2.2]

theorem Passage.tip (s : Passage a d q) (n : ℕ) (i : CubicSite)
    (hi : depth i = 0) :
    (q (n+2)).psi (nose i n) = c3Zero ∧
    ∀ k, (q (n+2)).chi (nose i n) k =
      quiet k + (attenuation n:ℂ)*((snapshot a d).chi i k - quiet k) := by
  induction n with
  | zero =>
    rw [s.hit]
    refine ⟨rfl,fun k => ?_⟩
    simp [attenuation,nose]
  | succ n ih =>
    rw [nextNose,forced s.free (n+1)]
    have dep := atDepth i n
    let j := lead (nose i n)
    have hj : depth j = 2*(n:ℤ)+2 := by unfold j; rw [leadDepth]; omega
    have m := s.ahead n j (by omega)
    have u (e) (ne : e ≠ 14) := (s.ahead n (nb j e)
      (by rw [stepDepth]; have := (bounds e).2.2 ne; omega)).2
    have w (e) : (q (n+2)).psi (nb j e) = c3Zero := by
      by_cases h : e = 14
      · subst e; change (q (n+2)).psi (back (lead (nose i n))) = _; rw [unwind,ih.1]
      · exact (u e h).1
    obtain ⟨p,v⟩ := coldStep _ _ j m.1.2 m.1.1 m.2.2 m.2.1 w
    refine ⟨p,fun k => ?_⟩
    have h (e) (ne : e ≠ 14) :
        (q (n+2)).chi (nb j e) k = (q (n+2)).chi j k := by rw [(u e ne).2,m.2.2]
    rw [v k,lastBond j (fun i => (q (n+2)).chi i k) h,show back j = nose i n from unwind _,ih.2,m.2.2]
    simp [attenuation,pow_succ]; ring

end DentOptics
