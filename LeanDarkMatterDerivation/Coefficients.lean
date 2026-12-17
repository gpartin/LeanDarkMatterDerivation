/- Copyright (c) 2026 Greg D. Partin. Released under the MIT license. -/
import LeanDarkMatterDerivation.Jet

noncomputable section
namespace Dent.Late
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter

/- The columns below are exact weak-launch coefficients, not samples of
a nonlinear trajectory. For E=(0,0,1), the Ψ columns are
 (C³−2C)E − i(C²−1)E, (C²−1)E − iCE, CE−iE, E, iE.
The χ columns are the convolutions of the quadratic sources with
1, D, D²−1, D³−2D. C has eigenvalues 1, 337/361 and 313/361, D = 1+C.
The identities below check the columns independently. Only p0 and p1
are used to prepare the physical history. -/
def p1 : Triple := ![⟨291168/47045881,-288/130321⟩,
  ⟨967692/47045881,-8088/130321⟩,
  ⟨-49272433/47045881,16464/130321⟩]
def p2 : Triple := ![⟨288/130321,0⟩,
  ⟨8088/130321,-12/361⟩,
  ⟨-16464/130321,-337/361⟩]
def p3 : Triple := ![0,
  ⟨12/361,0⟩,
  ⟨337/361,-1⟩]
def p4 : Triple := ![0,
  0,
  1]
def p5 : Triple := ![0,
  0,
  ⟨0,1⟩]
def d2 : Triple := ![⟨-22753676252160/15181127029874798299,-49830515712/42052983462257059⟩,
  ⟨-4416053521221216/15181127029874798299,-97056/893871739⟩,
  ⟨-949853509620460417/15181127029874798299,9182000568384/42052983462257059⟩]
def d3 : Triple := ![⟨-120739622376307968/5480386857784802185939,-148269914152704/15181127029874798299⟩,
  ⟨-15782012842216819980/5480386857784802185939,-100452960/322687697779⟩,
  ⟨-935643848309345673027/5480386857784802185939,9600065918668224/15181127029874798299⟩]
def d4 : Triple := ![⟨-460079282789008897824/1978419655660313589123979,-210419989494670080/5480386857784802185939⟩,
  ⟨-21684813940829519332476/1978419655660313589123979,-61831466928/116490258898219⟩,
  ⟨-737282569318356288548143/1978419655660313589123979,6028251659794917216/5480386857784802185939⟩]
def d5 : Triple := ![⟨-825835965638933843962848/714209495693373205673756419,-197364449228588143488/1978419655660313589123979⟩,
  ⟨-21932184218302209866806272/714209495693373205673756419,-28583278509312/42052983462257059⟩,
  ⟨-433298656827966188406175356/714209495693373205673756419,2886815487906487631232/1978419655660313589123979⟩]

def p0 := C p1 - p2

theorem columns1 :
    C p1 - p0 = p2 ∧ D 0 - 0 + source p1 = d2 := by
  constructor
  · simp [p0]
  · funext j
    simp only [Pi.add_apply,Pi.sub_apply,D]
    fin_cases j <;> apply Complex.ext <;>
      norm_num [d2,p1,L,source,C,Complex.mul_re,Complex.mul_im,
        Complex.div_re,Complex.div_im]

theorem columns2 :
    C p2 - p1 = p3 ∧ D d2 - 0 + source p2 = d3 := by
  constructor
  · funext j
    fin_cases j <;> apply Complex.ext <;>
      norm_num [p1,p2,p3,C,L,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  · funext j
    simp only [Pi.add_apply,Pi.sub_apply,D]
    fin_cases j <;> apply Complex.ext <;>
      norm_num [d2,d3,p2,L,source,C,Complex.mul_re,Complex.mul_im,
        Complex.div_re,Complex.div_im]

theorem columns3 :
    C p3 - p2 = p4 ∧ D d3 - d2 + source p3 = d4 := by
  constructor
  · funext j
    fin_cases j <;> apply Complex.ext <;>
      norm_num [p2,p3,p4,C,L,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  · funext j
    simp only [Pi.add_apply,Pi.sub_apply,D]
    fin_cases j <;> apply Complex.ext <;>
      norm_num [d2,d3,d4,p3,L,source,C,Complex.mul_re,Complex.mul_im,
        Complex.div_re,Complex.div_im]

theorem columns4 :
    C p4 - p3 = p5 ∧ D d4 - d3 + source p4 = d5 := by
  constructor
  · funext j
    fin_cases j <;> apply Complex.ext <;>
      norm_num [p3,p4,p5,C,L,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  · funext j
    simp only [Pi.add_apply,Pi.sub_apply,D]
    fin_cases j <;> apply Complex.ext <;>
      norm_num [d3,d4,d5,p4,L,source,C,Complex.mul_re,Complex.mul_im,
        Complex.div_re,Complex.div_im]

def q (n : ℕ) (t : ℝ) := solution (init p0) (init p1) t n
def story (t : ℝ) (n : ℕ) := encode t (q n t)

theorem natural (t : ℝ) : Stage1.FreelyEvolves h (fun n => native (story t n)) := by
  simpa only [exact_solution,story,q] using free h (encode t (init p0)) (encode t (init p1))

theorem next (t : ℝ) (n : ℕ) :
    story t (n+2) = step h (story t n) (story t (n+1)) := by
  simp only [story,q,solution,commute]

theorem first : Matches (q 1 0) 9 p1 0 := by simpa only [q,solution] using init_ok p1

theorem hit2 : Matches (q 2 0) 8 p2 d2 := by
  have b := weak_step (smaller (init_ok p0) (m := 8) (by decide)) first
  rw [columns1.1, columns1.2] at b
  exact b

theorem hit3 : Matches (q 3 0) 7 p3 d3 := by
  have b := weak_step (smaller first (m := 7) (by decide)) hit2
  rw [columns2.1, columns2.2] at b
  exact b

theorem hit4 : Matches (q 4 0) 6 p4 d4 := by
  have b := weak_step (smaller hit2 (m := 6) (by decide)) hit3
  rw [columns3.1, columns3.2] at b
  exact b

theorem hit5 : Matches (q 5 0) 5 p5 d5 := by
  have b := weak_step (smaller hit3 (m := 5) (by decide)) hit4
  rw [columns4.1, columns4.2] at b
  exact b

theorem hit6 : Matches (q 6 0) 4 (C p5 - p4) (D d5 - d4 + source p5) :=
  weak_step (smaller hit4 (by decide)) hit5

end Dent.Late
