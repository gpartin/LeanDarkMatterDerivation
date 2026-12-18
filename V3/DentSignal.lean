import DentForce
import DentMomentum
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

/-- Whole-aperture projection of the launched transverse polarization. -/
def signal (D : Patch) (A : Axis) (q : History) (n : ℕ) :=
  projection A D (Carrier.amp q n) (Carrier.amp q (n+1))

theorem integrated (A : Axis) (D : Patch) (a : Probe) (d : ℝ) (hd : wide D) :
    projection A D (front a.amp) (outWave a d) =
      projection A D (spot rear (backAmp a)) (front a.amp) +
      Wave.tick^2 * projection A D (front a.amp) (spot O (gain a d * a.amp)) := by
  have g : projection A D (front a.amp) (outWave a d) =
      projection A D (spot rear (backAmp a)) (front a.amp) +
      Wave.tick^2 * (projection A D (front a.amp) (spot O (gain a d * a.amp)) +
      2*projection A D (front a.amp) (fun l => bonds l (front a.amp))) := by
    simp only [projection,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
    rw [impulse]
    ring
  simpa only [noSpring A a.amp hd, mul_zero,add_zero] using g

theorem crossing (a : Probe) (z : ℂ) (d : ℝ) (hz : run a z 2 = snapshot a d)
    (D : Patch) (hd : wide D) (A : Axis) (hr : ∀ e, A (c19Reverse e) = -A e) :
    signal D A (run a z) 1 = A 17 * (backAmp a).re * a.amp / 2 ∧
    signal D A (run a z) 2 = signal D A (run a z) 1 +
      Wave.tick^2 * (-(A 0) * a.amp * (gain a d * a.amp)) := by
  have t : Carrier.amp (run a z) 2 = front a.amp := by
    funext i; rw [Carrier.amp,hz]; rfl
  have u : Carrier.amp (run a z) 3 = outWave a d := by
    funext i
    rw [Carrier.amp,show run a z 3 = advance Wave.tick (incident a) (run a z 2) by rfl,hz]
    rfl
  have v : Carrier.amp (run a z) 1 = spot rear (backAmp a) := rfl
  change projection A D _ (Carrier.amp (run a z) 2) = _ ∧
    projection A D (Carrier.amp (run a z) 2) (Carrier.amp (run a z) 3) =
      projection A D (Carrier.amp (run a z) 1) (Carrier.amp (run a z) 2) + _
  rw [v,t,u,integrated A D a d hd,← Complex.ofReal_mul,outgoing A D _ _ hd hr]
  exact ⟨incoming A D a hd hr,rfl⟩

def actual (a : Probe) := run a 19
def comparison (a : Probe) := run a ((rewind a).chi O 2 + (baseDrop a : ℂ))

theorem components (a : Probe) (z : ℂ) (d : ℝ) (hz : run a z 2 = snapshot a d)
    (D : Patch) (hd : wide D) :
    signal D crossAxis (run a z) 1 = 0 ∧
    signal D along (run a z) 1 = (backAmp a).re * a.amp ∧
    signal D crossAxis (run a z) 2 = Wave.tick^2 * gain a d * a.amp^2 ∧
    signal D along (run a z) 2 = (backAmp a).re * a.amp := by
  obtain ⟨s,t⟩ := crossing a z d hz D hd crossAxis (by
    intro e; simp [crossAxis,c19_reverse_coord])
  obtain ⟨f,g⟩ := crossing a z d hz D hd along (by
    intro e; simp [along,c19_reverse_coord]; ring)
  rw [s] at t
  rw [f] at g
  rw [s,t,f,g]
  norm_num [along,crossAxis,c19Coord]
  repeat' first | constructor | ring

/-- Remove only the material rows in the diagnostic, never in evolution. -/
def bare (x : Q) : Q := ⟨fun _ => c3Zero,x.chi⟩
def material (q : History) (i : CubicSite) :=
  Stage2.nativeEnergy (q 2) (q 3) i - Stage2.nativeEnergy (bare (q 2)) (bare (q 3)) i

theorem ordinary (a : Probe) (z : ℂ) (d : ℝ) (hz : run a z 2 = snapshot a d)
    (i : CubicSite) :
    material (run a z) i = if i = O then 361/2 else 0 := by
  have p : (run a z 2).psi = fun _ => c3Zero := by rw [hz]; rfl
  simp only [material,Stage2.nativeEnergy,bare,p,rebound a z d hz]
  by_cases hi : i = O
  · subst i
    norm_num [difference,incident,Dent.Sheets.fields,Dent.Sheets.xy,
      Dent.Dynamic.crest,c3Zero,density,Fin.sum_univ_succ,Complex.normSq_apply]
    ring
  · have nil : (![0,0,0] : C3) = c3Zero := by funext j; fin_cases j <;> rfl
    simp [incident,Dent.Sheets.fields,Dent.Sheets.xy,Dent.Dynamic.crest,hi,nil,show -c3Zero = c3Zero by funext j; simp [c3Zero]]

end DentOptics
