import DentWake
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


def trailing (i : CubicSite) : Prop := lead i ∈ strip
instance (i : CubicSite) : Decidable (trailing i) := inferInstanceAs (Decidable (lead i ∈ strip))

def pairOne (a : Probe) : Q :=
  ⟨(incident a).psi,fun i => if i = back rear then ![0,backAmp a,a.bias] else (incident a).chi i⟩

def pairTwo (a : Probe) (d : ℝ) : Q :=
  ⟨fun _ => c3Zero,fun i => if trailing i then ![0,a.amp,a.bias] else (snapshot a d).chi i⟩

/-- Separation by one diagonal step, swapping transverse slots for the delayed sample. -/
def train (a : Probe) (d : ℝ) :=
  evolve Wave.tick (advance Wave.tick (pairTwo a d) (pairOne a)) (pairOne a)

theorem unforced (a : Probe) (d : ℝ) : Stage1.FreelyEvolves Wave.tick (train a d) := free _ _ _
theorem trainTwo (a : Probe) (d : ℝ) : train a d 2 = pairTwo a d :=
  involutiveAdvance _ _
theorem trainThree (a : Probe) (d : ℝ) :
    train a d 3 = advance Wave.tick (pairOne a) (pairTwo a d) := by
  rw [forced (unforced a d) 1,trainTwo]; rfl

theorem separation (i : CubicSite) (h : trailing i) : depth i = -2 := by
  have t := stripZero _ h
  rw [leadDepth] at t
  omega

theorem clean (i : CubicSite) (h : depth i = 0) : ¬trailing i :=
  fun t => by have := separation i t; omega

def swapXY (v : C3) : C3 := ![v 1,v 0,v 2]

theorem delayedSamples (a : Probe) (d : ℝ) :
    (train a d 1).chi (back rear) = swapXY (frame a.k ((beam a.toLaunch a.k 0).chi rear)) ∧
    ∀ i ∈ strip, (train a d 2).chi (back i) = swapXY (frame a.k ((beam a.toLaunch a.k 1).chi i)) := by
  obtain ⟨_,p,q⟩ := aperture a
  constructor
  · rw [← p]
    change (pairOne a).chi (back rear) = _
    simp [pairOne,swapXY,incident,spot]
  · intro i hi
    have f : trailing (back i) := by unfold trailing; rw [wind]; exact hi
    rw [trainTwo,← q i hi]
    simp [swapXY,pairTwo,f,snapshot,layer,front,hi,background,baseDrop]

theorem pairP (a : Probe) (d : ℝ) :
    (train a d 3).psi = fun i => -(incident a).psi i := by
  rw [trainThree]
  funext i k
  fin_cases k <;> simp [advance,advanceRow,kickP,pairOne,pairTwo,c3Zero,c3Add,c3ScaleReal,
    W,lap,wedge,scalarC19Laplacian,adj]

def well (v : C3) : ℝ := -(3*(density v - 361)^5/19^8)

theorem splitC (x y : Q) (i : CubicSite) (k : Fin 3) :
    (advance Wave.tick x y).chi i k =
    2*y.chi i k - x.chi i k + (Wave.tick:ℂ)^2 *
    (onC y i k + ((2/361:ℝ):ℂ)*adj (y.psi i) (lap (W y) i) k +
     2*bonds i (fun j => y.chi j k)) := by
  have l : lap y.chi i k = - bonds i (fun j => y.chi j k) := by
    simp only [lap,scalarC19Laplacian,bonds,nb,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [advance,advanceRow,kickC,c3ScaleReal,c3Add,l,onC]
  push_cast
  ring

theorem trainStep (a : Probe) (d : ℝ) (i : CubicSite) (k : Fin 3) :
    (train a d 3).chi i k =
    2*(pairTwo a d).chi i k - (pairOne a).chi i k + (Wave.tick:ℂ)^2 *
    ((well ((pairTwo a d).chi i) : ℂ)*(pairTwo a d).chi i k +
     2*bonds i (fun j => (pairTwo a d).chi j k)) := by
  rw [trainThree,splitC]
  simp [onC,well,show (pairTwo a d).psi i = c3Zero from rfl,adj,density,c3Zero]
  left; fin_cases k <;> rfl

end DentOptics
