module

import Mathlib.Algebra.Polynomial.Roots
public import J2.Check.BoxForm

/-! # Reading weighted homogeneous components from packed polynomial identities -/

@[expose] public section
namespace J2.Check.Box
open Polynomial

namespace Code

/-- Keep one digit in its original position. -/
def pick : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _+1, 0, i => i%64
  | n+1, j+1, i => if i < 64 then 0 else 64*pick n j (i/64)

def offset (b k : ℕ) := b*(k%256)+3*(k/256%256)+k/65536

def layer (b n : ℕ) : Packed.Codes → Packed.Codes
  | [] => []
  | (k,i)::l =>
    let v := if offset b k ≤ n then pick 128 (n-offset b k) i else 0
    if v = 0 then layer b n l else (k,v)::layer b n l

variable {K : Type*} [Field K]

noncomputable def series (x : K) : ℕ → ℕ → K[X]
  | 0, _ => 0
  | n+1, i => if i < 64 then C (i : K)
    else C ((i%64 : ℕ) : K)+C x*X*series x n (i/64)

theorem series_eval (x t : K) (m i : ℕ) :
    (series x m i).eval t = digits (x*t) m i := by
  induction m generalizing i with
  | zero => simp [series,digits]
  | succ m ih =>
    rw [series,digits]
    split <;> simp only [Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,ih]

theorem digits_zero (x : K) (m : ℕ) : digits x m 0 = 0 := by
  cases m <;> simp [digits]

theorem digits_shift (x : K) (m i : ℕ) :
    digits x (m+1) (64*i) = x*digits x m i := by
  by_cases he : i = 0
  · simp [he,digits_zero]
  rw [digits,ite_eq_right (by omega)]
  simp

theorem series_coeff (x : K) (m i j : ℕ) :
    (series x m i).coeff j = digits x m (pick m j i) := by
  induction m generalizing i j with
  | zero => simp [series,digits]
  | succ m ih =>
    cases j with
    | zero =>
      rw [pick,digits,ite_eq_left (Nat.mod_lt _ (by decide)),series]
      split
      · next h => simp [Nat.mod_eq_of_lt h]
      rw [mul_assoc,coeff_add,coeff_C_zero,coeff_C_mul,coeff_X_mul_zero,mul_zero,add_zero]
    | succ j =>
      rw [pick,series]
      split
      · simp [digits_zero]
      rw [digits_shift,mul_assoc,coeff_add,coeff_C,ite_eq_right (by omega),zero_add,coeff_C_mul,
        coeff_X_mul,ih]

def scale (e : Env K) (b : ℕ) (t : K) : Env K :=
  ⟨e.x*t,e.y*t^b,e.z*t^3,e.t*t⟩

noncomputable def graded (e : Env K) (b : ℕ) : Packed.Codes → K[X]
  | [] => 0
  | (k,i)::l =>
    C (e.y^(k%256)*e.z^(k/256%256)*e.t^(k/65536)) *
    (series e.x 128 i*X^(offset b k)) + graded e b l

theorem graded_eval (e : Env K) (b : ℕ) (t : K) (l : Packed.Codes) :
    (graded e b l).eval t = val (scale e b t) l := by
  induction l with
  | nil => simp [graded,val]
  | cons a l ih =>
    obtain ⟨k,i⟩ := a
    rw [graded,val,Polynomial.eval_add,ih,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_mul,series_eval,Polynomial.eval_pow,Polynomial.eval_X]
    simp only [scale,offset,pow_add,pow_mul,mul_pow]
    ring

theorem graded_coeff (e : Env K) (b n : ℕ) (l : Packed.Codes) :
    (graded e b l).coeff n = val e (layer b n l) := by
  induction l with
  | nil => simp [graded,val,layer]
  | cons a l ih =>
    obtain ⟨k,i⟩ := a
    rw [graded,coeff_add,ih,coeff_C_mul,coeff_mul_X_pow',layer]
    by_cases hn : offset b k ≤ n
    · rw [ite_eq_left hn,ite_eq_left hn,series_coeff]
      split
      · next h => rw [h,digits_zero,mul_zero,zero_add]
      rfl
    rw [ite_eq_right hn,ite_eq_right hn,ite_eq_left rfl,mul_zero,zero_add]

theorem layer_value [Infinite K] (e : Env K) (b n : ℕ) (l : Packed.Codes) {f : K[X]}
    (h : ∀ t, f.eval t = val (scale e b t) l) :
    f.coeff n = val e (layer b n l) := by
  have he : f = graded e b l := Polynomial.funext fun t => (h t).trans (graded_eval e b t l).symm
  rw [he,graded_coeff]

end Code

end J2.Check.Box
