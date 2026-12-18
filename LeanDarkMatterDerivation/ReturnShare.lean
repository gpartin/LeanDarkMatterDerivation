/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.WakeFields

noncomputable section
namespace Dent.WakeTest.Memory
open Dent.Ring.Return Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G


/-- Direct signed carrier increment in the actual update, including
the entire area response. Subtraction is an algebraic ledger only. -/
def carrier (x : Duo) (i : Site) :=
  (h:ℂ)^2 * (-(wt (x.p i):ℂ)*x.c i - (2/361)*star (x.p i)*lap (area (row x)) i)

def field (s : Bool) := runProbe s true
def gap (n : ℕ) (i : Site) := ‖(field false n).c i‖ - ‖(field true n).c i‖
def remainder (s : Bool) :=
  (field s 4).c O - carrier (field s 3) O

theorem full_split (s : Bool) :
    remainder s = 2*(field s 3).c O - (field s 2).c O +
      (h:ℂ)^2 * ac (probe (field s 3)) O := by
  have eq : field s 4 = tick (field s 2) (field s 3) := rfl
  rw [remainder,eq]
  simp only [tick,reaction,carrier,ac,row,probe];push_cast;ring

theorem no_current_load (s) : carrier (field s 2) O = 0 := by
  rw [carrier,field,(free_launch s true).2.2.1,zeroP _ _ _ _ (by decide)]
  simp [wt]

def AP (s : Bool) (i : Site) := (C3n s i).mul (P3 s i)
def AU (s : Bool) (i : Site) := (C3n s i).mul (U3 s i)
def kept (s : Bool) : G :=
  chiNum e (scale grow (C s O)) zero (U3 s O) (C3n s O)
    zero (diff (AU s) O) (diff (C3n s) O)
def whole (s : Bool) : G :=
  chiNum e (scale grow (C s O)) (P3 s O) (U3 s O) (C3n s O)
    (diff (AP s) O) (diff (AU s) O) (diff (C3n s) O)

theorem second (s) : field s 2 = Y s := by
  rw [field,(free_launch s true).2.2.1,Bool.and_true];rfl
theorem third (s) : field s 3 = Z s := by
  rw [field,(free_launch s true).2.2.2,Bool.and_true];rfl
theorem fourth (s) : field s 4 = tick (Y s) (Z s) := by
  rw [← second,← third];rfl

theorem a3 (s) : (diff (AU s) O).val = (e:ℂ)^2*lap (area (probe (Z s))) O := by
  rw [← Int.cast_pow];exact diff_enc (area_enc (c3 s) (u3 s)) O

attribute [local irreducible] Z Y P3 U3 C3n probeNum chiNum diff e d field

theorem whole_ok (s) : (whole s).val = f*(field s 4).c O := by
  have b : (diff (AP s) O).val = (e:ℂ)^2*lap (area (row (Z s))) O := by
    rw [← Int.cast_pow];exact diff_enc (area_enc (c3 s) (p3 s)) O
  rw [fourth]
  exact chi_ok e _ _ _ _ _ _ _ (Y s) (Z s) O (lift2 _ _ (c2 s _))
    (p3 s _) (u3 s _) (c3 s _) (a3 s) b (diff_enc (c3 s) _)

def silent (x : Duo) : Duo := ⟨fun _ => 0,x.u,x.c⟩

theorem kept_ok (s) : (kept s).val = f*remainder s := by
  have v : remainder s = (tick (Y s) (silent (Z s))).c O := by
    rw [full_split,second,third]
    simp only [tick,reaction,silent,ac,row,probe,star_zero,zero_mul,mul_zero,
      show wt 0 = 0 by simp [wt]];push_cast;ring
  rw [v]
  exact nodeC e _ _ _ _ _ (Y s) (silent (Z s)) O (lift2 _ _ (c2 s _))
    rfl (u3 s _) (c3 s _) (a3 s) (diff_enc (c3 s) _)

/-- Integer enclosures for a difference of magnitudes, in ten-thousandths. -/
def low (a b : G) := a.x - (|b.x| + |b.y|)
def high (a b : G) := |a.x| + |a.y| - b.x
def box (m : ℤ) (a b : G) (l u : ℤ) : Prop :=
  m*l < 10000*low a b ∧ 10000*high a b < m*u
instance (m : ℤ) (a b : G) (l u : ℤ) : Decidable (box m a b l u) := by
  unfold box;infer_instance

theorem bounds (a : G) : (a.x:ℝ) ≤ ‖a.val‖ ∧ ‖a.val‖ ≤ |(a.x:ℝ)| + |(a.y:ℝ)| := by
  refine ⟨Complex.re_le_norm _,?_⟩
  rw [val_eq]
  exact (norm_add_le _ _).trans (by simp)

theorem extract {m l u : ℤ} {a b : G} {z w : ℂ} (pos : 0 < m)
    (x : a.val = m*z) (y : b.val = m*w) (k : box m a b l u) :
    (l:ℝ)/10000 < ‖z‖ - ‖w‖ ∧ ‖z‖ - ‖w‖ < (u:ℝ)/10000 := by
  have mp : (0:ℝ) < m := by exact_mod_cast pos
  have a' := bounds a
  have b' := bounds b
  rw [x,norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp] at a'
  rw [y,norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp] at b'
  have l' : (m:ℝ)*l < 10000*((a.x:ℝ)-(|(b.x:ℝ)|+|(b.y:ℝ)|)) := by
    unfold box low at k;exact_mod_cast k.1
  have u' : 10000*(|(a.x:ℝ)|+|(a.y:ℝ)|-(b.x:ℝ)) < (m:ℝ)*u := by
    unfold box high at k;exact_mod_cast k.2
  constructor <;> apply (mul_lt_mul_iff_right₀ mp).mp <;> linarith

end Dent.WakeTest.Memory
