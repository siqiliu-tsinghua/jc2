module

public import J2.Dense.Solve

/-! # Coefficient formulas for derivatives, polynomial products and the square substitution -/

@[expose] public section
noncomputable section
namespace J2.Dense
open Polynomial

abbrev Sequence := ℕ → Term

namespace Sequence

def slots (n d : ℕ) : Sequence := fun i => if i ≤ d then .input (n+i) else 0
def scalar (a : Term) (s : Sequence) : Sequence := fun i => a*s i
def mon (n : ℕ) : Sequence := fun i => if i = n then 1 else 0
def away (n : ℕ) : Sequence := fun i => .int ((-1)^(n-i)*↑(n.choose i))
def plus (s t : Sequence) : Sequence := fun i => s i+t i
def diff (s t : Sequence) : Sequence := fun i => s i-t i
def deriv (s : Sequence) : Sequence := fun i => s (i+1)*Term.int (i+1:ℕ)
def shift (s : Sequence) : Sequence
  | 0 => 0
  | i+1 => s i
def prod (s t : Sequence) : Sequence :=
  fun i => Term.total (fun j => s j*t (i-j)) (i+1)

/-- Coefficient at the point one after doubling the powers and optionally
multiplying by an extra power of the variable. -/
def diag (s : Sequence) (n ε i : ℕ) : Term :=
  Term.total (fun j => s j*Term.int ((2*j+ε).choose i)) (n+1)

end Sequence

open Term

variable {K : Type*} [Field K] {e : Env K} {f g : K[X]} {s t : Sequence}
    {n d : ℕ}

def View (e : Env K) (s : Sequence) (f : K[X]) := ∀ i, Term.eval e (s i) = f.coeff i

namespace View

theorem slots (hd : f.natDegree ≤ d) (hn : n+d < 512)
    (h : ∀ i ≤ d, e.z (n+i) = f.coeff i) : View e (.slots n d) f := by
  intro i
  rw [Sequence.slots]
  split
  next hi => rw [eval_input _ (by omega),h i hi]
  next hi => rw [Term.eval_ofNat,Nat.cast_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

theorem scalar (h : View e s f) (a : Term) :
    View e (.scalar a s) (C (Term.eval e a)*f) := by
  intro i
  rw [Sequence.scalar,Term.eval_mul,h,coeff_C_mul]

theorem mon (e : Env K) (n : ℕ) : View e (.mon n) (X^n) := by
  intro i
  rw [Sequence.mon,coeff_X_pow]
  split <;> rw [Term.eval_ofNat] <;> simp

theorem away (e : Env K) (n : ℕ) : View e (.away n) ((X-1)^n) := by
  intro i
  rw [Sequence.away,show (X-1:K[X]) = X+C (-1) by simp [sub_eq_add_neg],
    coeff_X_add_C_pow,eval_int]
  push_cast
  rfl

theorem plus (h : View e s f) (k : View e t g) : View e (.plus s t) (f+g) := by
  intro i
  rw [Sequence.plus,Term.eval_add,h,k,coeff_add]

theorem diff (h : View e s f) (k : View e t g) : View e (.diff s t) (f-g) := by
  intro i
  rw [Sequence.diff,Term.eval_sub,h,k,coeff_sub]

theorem deriv (h : View e s f) : View e (.deriv s) (derivative f) := by
  intro i
  rw [Sequence.deriv,Term.eval_mul,h,eval_int,coeff_derivative]
  push_cast
  rfl

theorem shift (h : View e s f) : View e (.shift s) (X*f) := by
  intro i
  cases i with
  | zero => rw [Sequence.shift,Term.eval_ofNat,Nat.cast_zero,coeff_X_mul_zero]
  | succ i => rw [Sequence.shift,h,coeff_X_mul]

theorem prod (h : View e s f) (k : View e t g) : View e (.prod s t) (f*g) := by
  intro i
  rw [Sequence.prod,eval_total,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l => f.coeff j * g.coeff l) i]
  apply Finset.sum_congr rfl
  intro j _
  rw [Term.eval_mul,h,k]

theorem diag (h : View e s f) (hd : f.natDegree ≤ n) (ε i : ℕ) :
    Term.eval e (s.diag n ε i) = ((f.comp (X^2)*X^ε).comp (X+C 1)).coeff i := by
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow' (by omega : f.natDegree < n+1)]
  rw [Sequence.diag,eval_total,sum_comp,Finset.sum_mul,sum_comp,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [Term.eval_mul,h,eval_int,Int.cast_natCast,mul_comp (C (f.coeff j)),C_comp,pow_comp,X_comp,
    ← pow_mul,mul_assoc,← pow_add,mul_comp,C_comp,pow_comp,X_comp,coeff_C_mul,
    coeff_X_add_C_pow,one_pow,one_mul]

end View

end J2.Dense
