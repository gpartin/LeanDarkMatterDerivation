/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Rebound

noncomputable section
namespace Dent.WakeTest.Memory
open Dent.Ring.Return Dent.Sheets
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Complex (I)
open G


def waveN (i : Site) : G := if i = O then one else if i = R then spin else zero
def packetN (i : Site) : G :=
  if i = R then ⟨76,0⟩ else if i ∈ insert O shell then zero
  else scale (-38) (diff waveN i)

theorem wave_eq : enc 1 waveN wave := by
  intro i
  simp only [waveN,wave]
  split_ifs <;> simp [one,spin,zero,val_eq]

theorem packet_eq : enc d packetN (released 0).p := by
  intro i
  by_cases r : i = R
  · subst i; rw [receiver];norm_num [packetN,val_eq,d]
  by_cases o : i = O
  · subst i; simp [packetN,r,source_empty,zero,val_eq]
  by_cases g : i ∈ shell
  · have z : (released 0).p i = 0 := by
      obtain ⟨j,_,m⟩ := Finset.mem_image.mp g
      rw [← m]; exact (release_other 0 j (fun a => r (by rw [← m,a];rfl))).1
    simp [packetN,r,g,z,zero,val_eq]
  rw [release_p,show packetN i = scale (-38) (diff waveN i) by simp [packetN,r,o,g],scalar,diff_enc wave_eq]
  simp [wave,r,o,launch,g,d];ring

def P (s : Bool) (i : Site) := if s then packetN i else zero
def C (s : Bool) := cN s true
def U (s : Bool) := uN s
def A (s : Bool) (i : Site) := (C s i).mul (P s i)
def Barea (s : Bool) := areaN s true s
def P3 (s : Bool) (i : Site) :=
  probeNum d (if s then scale d (waveN i) else zero) (U s i) (P s i) (C s i) (diff (A s) i)
def U3 (s : Bool) (i : Site) :=
  probeNum d (beforeN i) (P s i) (U s i) (C s i) (diff (Barea s) i)
def C3n (s : Bool) (i : Site) :=
  chiNum d ⟨19*d,0⟩ (P s i) (U s i) (C s i)
    (diff (A s) i) (diff (Barea s) i) (diff (C s) i)

def Y (s : Bool) := sample s true s
def Z (s : Bool) := next s true s
theorem p2 (s) : enc d (P s) (Y s).p := by
  cases s
  · intro i; simp [P,Y,sample,zero,val_eq]
  · exact packet_eq

theorem c2 (s) : enc d (C s) (Y s).c := c_okay s true s
theorem u2 (s) : enc d (U s) (Y s).u := u_okay s true s
theorem pa (s i) : (diff (A s) i).val = (d:ℂ)^2*lap (area (row (Y s))) i := by
  rw [← Int.cast_pow]
  exact diff_enc (area_enc (c2 s) (p2 s)) i
theorem ua (s i) : (diff (Barea s) i).val = (d:ℂ)^2*lap (area (probe (Y s))) i := by
  rw [← Int.cast_pow]
  exact diff_enc (area_ok s true s) i

def swap (x : Duo) : Duo := ⟨x.u,x.p,x.c⟩

attribute [local irreducible] d diff probeNum chiNum

theorem p3 (s) : enc e (P3 s) (Z s).p := by
  intro i
  have k : (if s then scale d (waveN i) else zero).val = d*(prior s).p i := by
    cases s
    · simp [prior,zero,val_eq]
    · simp [prior,scalar,wave_eq i]
  exact probe_ok d _ _ _ _ _ (swap (prior s)) (swap (Y s)) i k (u2 s i) (p2 s i)
    (c2 s i) (pa s i)

theorem u3 (s) : enc e (U3 s) (Z s).u := by
  intro i
  exact probe_ok d _ _ _ _ _ (prior s) (Y s) i (before_ok s i) (p2 s i) (u2 s i)
    (c2 s i) (ua s i)

theorem c3 (s) : enc e (C3n s) (Z s).c := by
  intro i
  have c : G.val ⟨19*d,0⟩ = d*(prior s).c i := by rw [val_eq];simp [prior];ring
  exact chi_ok d _ _ _ _ _ _ _ (prior s) (Y s) i c (p2 s i) (u2 s i)
    (c2 s i) (ua s i) (pa s i) (diff_enc (c2 s) i)

end Dent.WakeTest.Memory
