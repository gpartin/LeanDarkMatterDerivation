import DentTrain
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


def tag (a : Probe) (d : ℝ) (n : ℕ) : Layer := fun i => (train a d n).chi i 1
def delayedAmp (a : Probe) := 2 * a.amp / 361

theorem tagTwo (a : Probe) (d : ℝ) (i : CubicSite) :
    tag a d 2 i = if trailing i then (a.amp : ℂ) else 0 := by
  rw [tag,trainTwo]
  by_cases k : trailing i <;> simp [pairTwo,k,snapshot,layer]

theorem taggedArrival (a : Probe) (d : ℝ) (i : CubicSite) (h : depth i = 0) :
    tag a d 3 i = front (delayedAmp a) i := by
  have t (j) : (pairTwo a d).chi j 1 = if trailing j then (a.amp:ℂ) else 0 := by
    simpa only [tag,trainTwo] using tagTwo a d j
  have k : i ≠ back rear := by intro e; subst i; exact absurd h (by decide)
  have l : (pairOne a).chi i 1 = 0 := by simp [pairOne,k,incident]
  have f (e) (ne : e ≠ 14) : (pairTwo a d).chi (nb i e) 1 = (pairTwo a d).chi i 1 := by
    have u : ¬trailing (nb i e) := by
      intro j; have m := separation _ j; rw [stepDepth] at m; have := (bounds e).2.2 ne; omega
    simp [t,u,clean _ h]
  rw [tag,trainStep,lastBond i _ f,t,t,l]
  have b : trailing (back i) ↔ i ∈ strip := by unfold trailing; rw [wind]
  by_cases m : i ∈ strip <;> norm_num [clean _ h,b,m,front,delayedAmp,show Wave.tick = 1/19 by rfl]
  ring

theorem sameTag (a : Probe) (d b : ℝ) (i : CubicSite) :
    tag a d 3 i = tag a b 3 i := by
  have t (j) : (pairTwo a d).chi j 1 = (pairTwo a b).chi j 1 := by
    by_cases k : trailing j <;> simp [pairTwo,k,snapshot,layer]
  rw [tag,tag,trainStep,trainStep]
  simp only [t]
  by_cases k : trailing i <;> simp [pairTwo,k,snapshot,layer]

theorem adjSame (a : Probe) (d b : ℝ) (i : CubicSite) :
    adj ((train a d 3).psi i) (lap (W (train a d 3)) i) 1 =
    adj ((train a b 3).psi i) (lap (W (train a b 3)) i) 1 := by
  have k (j) : (train a d 3).chi j 1 = (train a b 3).chi j 1 := sameTag _ _ _ _
  simp [adj,lap,scalarC19Laplacian,W,wedge,pairP,k,incident,Dent.Sheets.fields,
    Dent.Sheets.xy,Dent.Dynamic.crest]

theorem response (a : Probe) (d b : ℝ) (i : CubicSite) :
    tag a d 4 i - tag a b 4 i =
    ((Wave.tick^2 * (well ((train a d 3).chi i) - well ((train a b 3).chi i)) : ℝ):ℂ) *
      tag a b 3 i := by
  have t (j) : (train a d 3).chi j 1 = (train a b 3).chi j 1 := sameTag _ _ _ _
  have p : (train a d 2).chi i 1 = (train a b 2).chi i 1 := (tagTwo _ _ _).trans (tagTwo _ _ _).symm
  rw [tag,tag,forced (unforced a d) 2,forced (unforced a b) 2,splitC,splitC,adjSame a d b]
  simp only [show 2+1 = (3:ℕ) by rfl, onC,t,p,pairP a d,pairP a b,well,tag]
  push_cast
  ring

end DentOptics
