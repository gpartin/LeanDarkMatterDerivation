import DentBalance
noncomputable section
namespace DentOptics
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes

attribute [local irreducible] train

def common (a : Probe) (d : ℝ) (i : CubicSite) :=
  2*tag a d 3 i - tag a d 2 i + (Wave.tick:ℂ)^2 *
    ((well ((train a d 3).chi i) : ℂ)*tag a d 3 i + 2*bonds i (tag a d 3))

theorem penalty (a : Probe) (d : ℝ) (i : CubicSite) :
    tag a d 4 i = common a d i -
      (if i = O then (Wave.tick:ℂ)^2 * (409/361) * tag a d 3 i else 0) := by
  rw [tag,forced (unforced a d) 2,splitC,areaPenalty]
  have p : density ((train a d 3).psi i) = if i = O then 1 else 0 := by
    rw [pairP]
    by_cases e : i = O
    · subst i; norm_num [O,incident,Dent.Sheets.fields,Dent.Sheets.xy,Dent.Dynamic.crest,
        density,Fin.sum_univ_succ,Complex.normSq_apply]
    · simp [e,incident,Dent.Sheets.fields,Dent.Sheets.xy,Dent.Dynamic.crest,
        density,Fin.sum_univ_succ,Complex.normSq_apply]
  simp only [show 2+1 = (3:ℕ) by rfl,common,well,onC,p,tag]
  unfold tag
  by_cases e : i = O
  · subst i; simp; ring
  · simp [e]

def correction (a : Probe) := -(Wave.tick^2 * (409/361) * delayedAmp a)

theorem referenceLaw (a : Probe) (D : Patch) (hd : wide D) :
    secondRead a (baseDrop a) D = delayedAmp a * correction a := by
  let b := baseDrop a
  have mir (i) : common a b (reflectX i) = common a b i := by
    have s (j) : tag a b 3 (reflectX j) = tag a b 3 j := congrFun (thirdMirror a j) 1
    have t : tag a b 2 (reflectX i) = tag a b 2 i := by rw [tag,tag,trainTwo,secondMirror]
    rw [common,common,s,t,thirdMirror,linkMirror _ s]
  let f := spot O (correction a)
  have eq (i) : delayedPlane a b 4 i - f i =
      if depth i = 0 then common a b i else 0 := by
    rw [delayedPlane,penalty]
    by_cases e : i = O
    · subst i
      rw [taggedArrival _ _ _ (by decide)]
      simp [f,spot,correction,show depth O = 0 by decide,front,strip]
    · simp [e,f,spot]
  have k : projection crossAxis D (front (delayedAmp a)) (delayedPlane a b 4) =
      projection crossAxis D (front (delayedAmp a)) f := by
    apply sub_eq_zero.mp
    rw [projectSub]
    apply symmetricZero _ D hd
    intro i; rw [eq,eq,reflectDepth,mir]
  rw [secondRead,onScreen,k]
  unfold f
  rw [outgoing _ _ _ _ hd (by intro e; simp [crossAxis,c19_reverse_coord])]
  norm_num [crossAxis,c19Coord]

end DentOptics
