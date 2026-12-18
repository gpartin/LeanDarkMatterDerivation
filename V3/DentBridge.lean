import LeanDarkMatterDerivation.DynamicPulse
import LightDeflection.GlobalImpulse
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

abbrev O := Dent.O
abbrev R := Dent.R
def far : CubicSite := nb R 0
def rear : CubicSite := nb R 14
def strip : Patch := {O,R,far}
def spot (p : CubicSite) (a : ℂ) : Layer := fun i => if i = p then a else 0
def front (a : ℝ) : Layer := fun i => if i ∈ strip then a else 0

def crossAxis : Axis := fun d => -(c19Coord 0 d : ℝ)
def along : Axis := fun d => (c19Coord 1 d : ℝ) + c19Coord 2 d

theorem rearAway : ∀ d, nb O d ≠ rear := by decide
theorem rearNe : O ≠ rear := by decide
theorem fromOrigin : ∀ d, nb O d ∈ strip ↔ d = 0 := by decide
theorem fromRear : ∀ d, nb rear d ∈ strip ↔ d = 17 := by decide

def layer (x : Layer) (c : Layer) : Q :=
  ⟨fun _ => c3Zero, fun i => ![x i,0,c i]⟩

structure Probe extends Launch where
  k : ℝ

def angle (e : ℝ) := Wave.phaseStep direction e - 2*e
def backAmp (a : Probe) : ℂ := Wave.carrier (mode a.toLaunch) (angle a.k) 0
def baseDrop (a : Probe) := 19-a.bias
def background (a : Probe) (i : CubicSite) : ℂ := if i ∈ strip then a.bias else 19

/-- Compact Maxwell samples on a rear site and a three-site aperture. -/
def incident (a : Probe) : Q :=
  ⟨(Dent.Sheets.fields Dent.Dynamic.crest).psi, fun i => ![spot rear (backAmp a) i,0,if i = rear then a.bias else 19]⟩
def reference (a : Probe) := layer (front a.amp) (fun i => if i = O then 19 else background a i)

def rewind (a : Probe) : Q := advance Wave.tick (reference a) (incident a)

def beginAt (a : Probe) (z : ℂ) : Q :=
  ⟨(rewind a).psi, fun i k =>
    if i = O ∧ k = 2 then z else (rewind a).chi i k⟩

def run (a : Probe) (z : ℂ) := evolve Wave.tick (beginAt a z) (incident a)
theorem freely (a : Probe) (z : ℂ) : Stage1.FreelyEvolves Wave.tick (run a z) :=
  free _ _ _

theorem involutiveAdvance (x y : Q) :
    advance Wave.tick (advance Wave.tick x y) y = x := by
  exact congrArg₂ (fun p c => (⟨p,c⟩ : Q))
    (show (advance Wave.tick (advance Wave.tick x y) y).psi = x.psi by
      funext i k; simp only [advance,advanceRow]; ring)
    (show (advance Wave.tick (advance Wave.tick x y) y).chi = x.chi by
      funext i k; simp only [advance,advanceRow]; ring)

theorem incidentArea (a : Probe) (i : CubicSite) :
    W (incident a) i = ![0, -(19:ℂ) * Dent.Dynamic.crest.p i, 0] := by
  funext k
  by_cases hi : i = O
  · subst i
    fin_cases k <;> simp [W, incident,rearNe, Dent.Sheets.fields, Dent.Sheets.xy,
    Dent.Dynamic.crest, wedge]
  · fin_cases k <;> simp [W,incident,Dent.Sheets.fields,Dent.Sheets.xy,Dent.Dynamic.crest,wedge,show i ≠ Dent.O from hi]

theorem centre (a : Probe) : (rewind a).chi O 2 = 19 - (409:ℂ)/6859 := by
  have g : lap (W (incident a)) O 1 = -456 := by
    have f : (fun i => W (incident a) i 1) =
        fun i => -Dent.area (Dent.Sheets.row Dent.Dynamic.crest) i := by
      funext i
      simp [incidentArea,Dent.area,Dent.Sheets.row,Dent.Dynamic.crest]; split <;> simp_all
    rw [lap, f, show scalarC19Laplacian infiniteGeometry
      (fun i => -Dent.area (Dent.Sheets.row Dent.Dynamic.crest) i) O =
      -Dent.lap (Dent.area (Dent.Sheets.row Dent.Dynamic.crest)) O by
        simp only [Dent.lap,scalarC19Laplacian, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro d _; ring]
    rw [Dent.Dynamic.working]
  have l : lap (incident a).chi O 2 = 0 := by
    change Dent.lap (fun i => if i = rear then (a.bias : ℂ) else 19) O = 0
    rw [Dent.mean_lap]
    simp only [rearNe,rearAway,ite_false, ← Finset.sum_mul]
    have w : (∑ d : C19Neighbor, (c19Weight d : ℂ)) = 24 := by exact_mod_cast Carrier.total
    rw [w]; ring
  simp only [rewind,advance,advanceRow,kickC,c3Add,c3ScaleReal,adj,g,l]
  norm_num [show Wave.tick = 1/19 by rfl,reference,layer,incident,spot,rearNe,
    Dent.Sheets.fields,Dent.Sheets.xy,Dent.Dynamic.crest,density,
    Fin.sum_univ_succ,Complex.normSq_apply]

def depthDrop : ℝ := 409/6859
def snapshot (a : Probe) (d : ℝ) := layer (front a.amp) (fun i => if i = O then (19:ℂ)-d else background a i)

theorem sample (a : Probe) (d : ℝ) : run a ((rewind a).chi O 2 + d) 2 = snapshot a d := by
  have e := involutiveAdvance (reference a) (incident a)
  change advance Wave.tick (beginAt a _) (incident a) = _
  apply congrArg₂ (fun p c => (⟨p,c⟩ : Q))
  · exact congrArg State.psi e
  · funext i k
    have t := congrArg (fun x : Q => x.chi i k) e
    change (advance Wave.tick (beginAt a _) (incident a)).chi i k = (snapshot a d).chi i k
    change (advance Wave.tick (rewind a) (incident a)).chi i k = (reference a).chi i k at t
    simp only [advance,advanceRow] at t ⊢
    rw [show (beginAt a ((rewind a).chi O 2 + d)).chi i k =
      (rewind a).chi i k + (if i = O ∧ k = 2 then d else 0) by
        by_cases hi : i = O <;> by_cases hk : k = 2 <;> simp [beginAt,hi,hk]]
    rw [sub_add_eq_sub_sub, sub_add_eq_add_sub, t]
    fin_cases k <;> by_cases h : i = O <;> simp [reference,layer,snapshot,h]

theorem wet (a : Probe) : run a 19 2 = snapshot a depthDrop := by
  simpa [centre,depthDrop, sub_add_cancel] using sample a depthDrop

theorem dry (a : Probe) : run a ((rewind a).chi O 2 + (baseDrop a:ℂ)) 2 = snapshot a (baseDrop a) :=
  sample a _

theorem v2Depth : ((Dent.Dynamic.after 0).c O) = 19 - (depthDrop : ℂ) := by
  rw [(Dent.Dynamic.response 0).1]; simp [depthDrop]

/-- The crossing has zero material amplitude, but retains material velocity. -/
theorem rebound (a : Probe) (z : ℂ) (d : ℝ) (hz : run a z 2 = snapshot a d) :
    (run a z 3).psi = fun i => -(incident a).psi i := by
  rw [show run a z 3 = advance Wave.tick (incident a) (run a z 2) by rfl,hz]
  funext i k
  fin_cases k <;> simp [advance,advanceRow,kickP,snapshot,layer,c3Zero,c3Add,c3ScaleReal,
    W,lap,wedge,scalarC19Laplacian,adj]

end DentOptics
