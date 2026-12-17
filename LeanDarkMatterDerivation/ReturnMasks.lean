/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.ReturnForce

noncomputable section
namespace Dent.Ring.Return
open Dent.Ring
open Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)


open G
def d : ℤ := 6859
def e := denominator d
def f := denominator e
def one : G := ⟨1,0⟩
def spin : G := ⟨0,-1⟩
def zero : G := ⟨0,0⟩
theorem one_val : one.val = 1 := by simp [val_eq,one]
theorem spin_val : spin.val = -I := by simp [val_eq,spin]

/-- Common denominator d for the spatial coefficients from RingResponse. -/
def maskP (b : G) (i : Site) :=
  (scale (19*(360*X i-2*stencil X i)) one).add (scale (19*(360*Y i-2*stencil Y i)) b)
def maskU (i : Site) : G := ⟨19*(360*S i-2*stencil S i),d*S i⟩
def maskC (i : Site) : G := ⟨19*d-405*S i-409*M i,0⟩

theorem mask_rule (b : ℂ) (hb : wt b = 1) (i : Site) :
    ((wt (carrier 1 b i)+wt (sensor i):ℝ):ℂ)*carrier 1 b i = carrier 1 b i := by
  by_cases z : onRing i
  · have q := (ring_data 1 b 1 unit1 hb i z).2.2.1
    simp [q,(empty _ (distinct z)).1,show wt 0 = 0 by simp [wt]]
  · simp [absent _ _ _ z]

theorem p_ok (b : G) (hb : wt b.val = 1) : enc d (maskP b) (second 1 b.val).p := by
  intro i
  rw [(expansions 1 b.val i).1,div_mul_eq_mul_div,mask_rule b.val hb i,lap_carrier,
    (masks i 1 b.val).1,maskP,plus,scalar,scalar,one_val]
  unfold d; push_cast;ring

theorem u_ok (b : G) (hb : wt b.val = 1) : enc d maskU (second 1 b.val).u := by
  intro i
  rw [(response _ _ _ unit1 hb i).1,U,(masks i 0 0).2,val_eq]
  simp only [maskU,alpha,d]
  push_cast;ring

theorem c_ok (b : G) (hb : wt b.val = 1) : enc d maskC (second 1 b.val).c := by
  intro i
  rw [(response _ _ _ unit1 hb i).2,C,(masks i 0 0).2,val_eq]
  simp only [maskC,gap,dent,d]
  push_cast;ring

def areaP (b : G) (i : Site) := (maskC i).mul (maskP b i)
def areaU (i : Site) := (maskC i).mul (maskU i)

def nearU (b : G) (i : Site) : G :=
  probeNum d (scale (d*S i) one) (maskP b i) (maskU i) (maskC i) (diff areaU i)
def nearC (b : G) (i : Site) : G :=
  chiNum d (scale (19*d) one) (maskP b i) (maskU i) (maskC i)
    (diff (areaP b) i) (diff areaU i) (diff maskC i)
def nearA (b : G) (i : Site) := (nearC b i).mul (nearU b i)

theorem ap_ok (b : G) (hb : wt b.val = 1) (i : Site) :
    (diff (areaP b) i).val = (d:ℂ)^2 * lap (area (row (second 1 b.val))) i := by
  rw [← Int.cast_pow]
  exact diff_enc (area_enc (c_ok b hb) (p_ok b hb)) i

theorem au_ok (b : G) (hb : wt b.val = 1) (i : Site) :
    (diff areaU i).val = (d:ℂ)^2 * lap (area (probe (second 1 b.val))) i := by
  rw [← Int.cast_pow]
  exact diff_enc (area_enc (c_ok b hb) (u_ok b hb)) i

attribute [local irreducible] probeNum chiNum diff

theorem u3_ok (b : G) (hb : wt b.val = 1) : enc e (nearU b) (runRing 1 b.val 3).u := by
  intro i
  refine probe_ok d _ _ _ _ _ (startRing 1 b.val) (second 1 b.val) i ?_
    (p_ok b hb i) (u_ok b hb i) (c_ok b hb i)
    (au_ok b hb i)
  rw [scalar,one_val,mul_one]
  simp only [startRing,(masks i 0 0).2,Int.cast_mul]

theorem c3_ok (b : G) (hb : wt b.val = 1) : enc e (nearC b) (runRing 1 b.val 3).c := by
  intro i
  refine chi_ok d _ _ _ _ _ _ _ (startRing 1 b.val) (second 1 b.val) i ?_
    (p_ok b hb i) (u_ok b hb i) (c_ok b hb i)
    (au_ok b hb i)
    (ap_ok b hb i) (diff_enc (c_ok b hb) i)
  rw [scalar,one_val];simp only [startRing];push_cast;ring

end Dent.Ring.Return
