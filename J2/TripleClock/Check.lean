module

public import J2.TripleClock.Terms

/-! # Kernel checks for the triangular series, residuals and elimination identity -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial J2.Dense

variable {K : Type*} [Field K] [CharP K 61] {t A : K} {e : ℕ} {R : K[X]}

structure Certificate where
  terms : Terms
  series : List Code
  errors : List Code
  multipliers : List Code

namespace Certificate

def seriesAt (x : Certificate) (i : ℕ) : Form :=
  if i = 0 then 1 else if 12 < i then 0 else .input (x.series.getD (i-1) [])

def errorAt (x : Certificate) (i : ℕ) : Form := .input (x.errors.getD i [])
def multiple (x : Certificate) (i : ℕ) : Form := .input (x.multipliers.getD i [])

def equation (x : Certificate) (i : ℕ) : Form :=
  Form.total (fun j => Form.total (fun k =>
    Form.int (weight i j k)*x.terms.first j*x.terms.other k*x.seriesAt (i-j-k))
      (width (i-j))) (width i) +
  if 12 < i then
    Form.int (↑(3*i:ℕ))*Form.second*Form.second*Form.second*Form.second*Form.second*
      x.errorAt (i-13)
  else 0

def combination (x : Certificate) : Form :=
  x.terms.z*x.terms.z + Form.total (fun j => x.multiple j*x.errorAt j) 4

def check (x : Certificate) (e : ℕ) : Bool :=
  x.terms.check e &&
  ((List.range 16).all fun i => Form.test 61 (x.equation (i+1))) &&
  Form.test 61 x.combination

theorem sound {x : Certificate} (hc : x.check e = true) (h : Chart t (e:K) A R) : False := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hc
  obtain ⟨⟨ht,he⟩,hc⟩ := hc
  obtain ⟨hz,hs⟩ := Terms.sound ht h
  apply hs.obstruction (by rw [Terms.first,one_eval]) (by rw [Terms.other,one_eval])
    h.an h.nz (fun i => Form.eval t A 0 (x.seriesAt i))
    (fun i => Form.eval t A 0 (x.errorAt i)) (fun i => Form.eval t A 0 (x.multiple i))
  · simp [seriesAt]
  · intro i hi
    simp [seriesAt,hi,show i ≠ 0 by omega]
  · rintro (_|i) h₁ h₂
    · omega
    have hu := Form.verified t A 0 (p := 61) (by decide) (by decide) (he i (by omega))
    simp only [equation,Form.eval_add,Form.eval_total,Form.eval_mul,Form.eval_int] at hu
    unfold row
    by_cases hi : 12 < i+1
    · simp only [ite_eq_left hi,Form.eval_mul,Form.eval_int,Form.eval_second,
        Int.cast_natCast] at hu ⊢
      linear_combination hu
    simpa only [ite_eq_right hi,zero_eval] using hu
  have hu := Form.verified t A 0 (p := 61) (by decide) (by decide) hc
  simp only [combination,Form.eval_add,Form.eval_mul,hz,Form.eval_total] at hu
  rw [show 14 = 7+7 by decide,pow_add]
  exact hu

end Certificate

end J2.TripleClock
