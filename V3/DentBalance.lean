import DentRead
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes


attribute [local irreducible] train

theorem linkMirror (x : Layer) (h : ∀ j, x (reflectX j) = x j) (i : CubicSite) :
    bonds (reflectX i) x = bonds i x := by
  unfold bonds
  conv_lhs => rw [← Equiv.sum_comp turnEquiv]
  exact Finset.sum_congr rfl fun d _ => by rw [preserveWeight,reflectedLink,h,h]

theorem firstMirror (a : Probe) (i : CubicSite) : (pairOne a).chi (reflectX i) = (pairOne a).chi i := by
  have c (j) (h : reflectX j = j) : reflectX i = j ↔ i = j := by
    constructor
    · intro e; rw [← twiceX i,e,h]
    · rintro rfl; exact h
  simp [pairOne,incident,spot,c rear (by decide),c (back rear) (by decide)]

theorem secondMirror (a : Probe) (i : CubicSite) :
    (pairTwo a (baseDrop a)).chi (reflectX i) = (pairTwo a (baseDrop a)).chi i := by
  have h : trailing (reflectX i) ↔ trailing i := by
    have e : lead (reflectX i) = reflectX (lead i) := reflectedLink i 17
    rw [trailing,trailing,e,reflectRow]
  simp [pairTwo,h,baseSymmetry]

theorem thirdMirror (a : Probe) (i : CubicSite) :
    (train a (baseDrop a) 3).chi (reflectX i) = (train a (baseDrop a) 3).chi i := by
  funext k
  rw [trainStep,trainStep,firstMirror,secondMirror,linkMirror _ (fun j =>
    congrFun (secondMirror a j) k)]

theorem areaPenalty (a : Probe) (d : ℝ) (i : CubicSite) :
    adj ((train a d 3).psi i) (lap (W (train a d 3)) i) 1 =
      if i = O then -24 * tag a d 3 O else 0 := by
  have h (j) (k : j ≠ O) : (train a d 3).psi j = c3Zero := by
    rw [pairP]; funext r
    fin_cases r <;> simp [incident,Dent.Sheets.fields,Dent.Sheets.xy,Dent.Dynamic.crest,
      show j ≠ Dent.O from k,c3Zero]
  by_cases k : i = O
  · subst i
    have p : (train a d 3).psi O = ![(-1:ℂ),0,0] := by
      rw [pairP]; funext r
      fin_cases r <;> simp [incident,Dent.Sheets.fields,Dent.Sheets.xy,Dent.Dynamic.crest,O]
    have v : ∀ e, nb O e ≠ O := by decide
    have w (e) : W (train a d 3) (nb O e) = 0 := by
      funext r
      fin_cases r <;> simp [W,wedge,h _ (v e),c3Zero]
    have t : ∑ e : C19Neighbor, (c19Weight e:ℂ) = 24 := by exact_mod_cast Carrier.total
    have z (r) : lap (W (train a d 3)) O r = 24 * W (train a d 3) O r := by
      change (∑ e, (c19Weight e:ℂ)*(W (train a d 3) O r - W (train a d 3) (nb O e) r)) = _
      simp [w,← Finset.sum_mul,t]
    simp only [adj,p,z]
    simp [W,wedge,p,tag]
  · simp [h _ k,k,adj,c3Zero]

end DentOptics
