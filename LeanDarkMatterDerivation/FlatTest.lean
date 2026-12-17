/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Inward

noncomputable section
namespace Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


/-- The same two Ψ layers. Replace only the initial χ data by the gap level. -/
def uniform (d : ProfileData) (s : Duo) : Duo := { s with c := fun _ => d.b }
variable (d : ProfileData) (t : ℝ)
def old := uniform d (prev d t)
def now := uniform d (mid d t)
def moved := tick (old d t) (now d t)

theorem flat_row (i) : lap (area (row (now d t))) i =
    (d.b:ℂ) * (20 * (medium d 1).p i) := by
  have e : area (row (now d t)) = fun j => (d.b:ℂ) * (medium d 1).p j := rfl
  rw [e]
  have q (f : Field) (x : ℂ) : lap (fun j => x*f j) i = x * lap f i := by
    simp only [mean_lap,mul_sub,Finset.mul_sum,mul_left_comm x]
  rw [q];unfold medium;dsimp only;rw [eig]

theorem flat_force (i) : ac (row (now d t)) i =
    ((d.b * (lift d.b - (1+40/361)*load d (i 0)):ℝ):ℂ) := by
  have u : lap (row (now d t)).c i = 0 := by
    simp [row,now,uniform,lap,scalarC19Laplacian]
  have a : (row (now d t)).c i = d.b := rfl
  have b : (row (now d t)).p i = (medium d 1).p i := rfl
  rw [ac,flat_row,u,a,b,power]
  have p : star ((medium d 1).p i) * (medium d 1).p i = (load d (i 0):ℂ) := by rw [sq,power]
  rw [wt,Complex.normSq_ofReal]
  unfold lift;push_cast;rw [← p];ring

def cf (x : ℤ) := d.b+h^2 *
    (d.b*(lift d.b-(1+40/361)*load d x) - (1+12/361)*t^2*d.b)
def uf (x : ℤ) := 2*t - h^2 * (((1+12/361)*d.b^2+t^2+load d x)*t)

theorem flat_components (i : Site) (hi : i 0 = 0 ∨ i 0 = 1) :
    (moved d t).c i = (cf d t (i 0):ℂ) ∧
    (moved d t).u i = (uf d t (i 0):ℂ) + t * I := by
  have e : area (probe (now d t)) = flat (fun x => (d.b:ℂ) * amp t x) := by
    funext j
    change (d.b:ℂ) * (mid d t).u j = _
    rw [here];rfl
  have l : lap (area (probe (now d t))) i = 6*(d.b:ℂ)*t := by
    rw [e,flat_lap]
    rcases hi with h0|h0 <;> norm_num [h0,amp] <;> ring
  have c : (now d t).u i = t := by
    change (mid d t).u i = _
    rw [here,amp,ite_eq_left hi]
  have o : (old d t).u i = t*(-I) := by
    change (prev d t).u i = _
    rw [earlier,amp,ite_eq_left hi]
  have g : wt ((now d t).p i) = load d (i 0) := power d 1 i
  have y : (now d t).c i = d.b := rfl
  have z : (old d t).c i = d.b := rfl
  have a : (moved d t).c i = (cf d t (i 0):ℂ) := by
    simp only [moved,tick,reaction,flat_force,l,c,y,z,wt,Complex.normSq_ofReal,
      Complex.star_def,Complex.conj_ofReal,cf]
    push_cast;ring
  have b : (moved d t).u i = (uf d t (i 0):ℂ) + t * I := by
    simp only [moved,tick,right,ap,l,g]
    simp only [probe,c,y,o,wt,Complex.normSq_ofReal,Complex.star_def,Complex.conj_ofReal,uf]
    push_cast;ring
  exact ⟨a,b⟩

theorem flat_pair (i : Site) (hi : i 0 = 0 ∨ i 0 = 1) :
    area (probe (moved d t)) i =
      (cf d t (i 0):ℂ) * ((uf d t (i 0):ℂ) + t * I) := by
  obtain ⟨a,b⟩ := flat_components d t i hi
  simp only [area,probe,a,b]

theorem new_dent (ht : 0 ≤ t) (s : t ≤ 1) :
    0 < wt ((moved exampleData t).c O) ∧
    wt ((moved exampleData t).c O) < wt ((now exampleData t).c O) ∧
    wt ((now exampleData t).c R) < wt ((moved exampleData t).c R) := by
  have e : 0 < cf exampleData t 0 ∧ cf exampleData t 0 < exampleData.b ∧
      exampleData.b < cf exampleData t 1 := by
    norm_num [cf,exampleData,load,lift,fill,inner,h]
    constructor
    · nlinarith
    constructor <;> nlinarith
  rw [(flat_components _ _ O (.inl rfl)).1,(flat_components _ _ R (.inr rfl)).1]
  have u (i) : (now exampleData t).c i = exampleData.b := rfl
  rw [u,u,show O 0 = 0 from rfl,show R 0 = 1 from rfl]
  simp only [wt,Complex.normSq_ofReal]
  obtain ⟨a,b,c⟩ := e
  exact ⟨mul_pos a a,mul_self_lt_mul_self a.le b,mul_self_lt_mul_self (a.trans b).le c⟩

theorem reversal :
    3*outflux h (probe (moved d t)) O 0 =
      k*h^2*t^2*cf d t 0*cf d t 1*d.m := by
  rw [outflux,flat_pair d t O (.inl rfl),flat_pair d t (nb O 0) (.inr rfl)]
  rw [show O 0 = 0 by rfl,show nb O 0 0 = 1 by rfl]
  norm_num [Complex.mul_re,Complex.mul_im,c19Weight,k]
  norm_num [uf,load]
  ring

theorem confirm (ht : 0 < t) (s : t ≤ 1) :
    0 < outflux h (probe (moved exampleData t)) O 0 := by
  have a : 0 < cf exampleData t 0 := by
    norm_num [cf,exampleData,load,lift,fill,inner,h]
    nlinarith
  have b : 0 < cf exampleData t 1 := by
    norm_num [cf,exampleData,load,lift,fill,inner,h]
    nlinarith
  have c := exampleData.loaded
  have kp : 0 < k := by unfold k h; norm_num
  have hp : 0 < h := by unfold h; norm_num
  apply (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<3)).mp
  rw [reversal]
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos kp (pow_pos hp _)) (pow_pos ht _)) a) b) c

theorem face : 3*outflux h (probe (post d t)) O 0 = J d t 0 := by
  rw [outflux,next_area]
  change 3*(h^2*(2/361)*2*(star (seen d t 1)*seen d t 0).im) =
      (6*h^2*(2/361)) * (star (seen d t 1)*seen d t 0).im
  ring

end Dent.Sheets
