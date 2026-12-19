module

public import J2.Check.Series

/-! # Integer polynomial expressions for sparse coefficient checks -/

@[expose] public section
namespace J2.Check

inductive SparseForm
  | int : ℤ → SparseForm
  | var : ∀ i : ℕ, i < 512 → SparseForm
  | plus : SparseForm → SparseForm → SparseForm
  | diff : SparseForm → SparseForm → SparseForm
  | prod : SparseForm → SparseForm → SparseForm
  | power : SparseForm → ℕ → SparseForm

namespace SparseForm

instance : Add SparseForm := ⟨plus⟩
instance : Mul SparseForm := ⟨prod⟩
instance : Sub SparseForm := ⟨diff⟩
instance : Pow SparseForm ℕ := ⟨power⟩
instance (n : ℕ) : OfNat SparseForm n := ⟨.int n⟩
instance : Neg SparseForm := ⟨fun x => 0-x⟩

def raised (p : Sum) : ℕ → Sum
  | 0 => [(1,1)]
  | i+1 => mul p (raised p i)

def code : SparseForm → Sum
  | .int n => emit 1 n []
  | .var i _ => atom i
  | .plus p q => add p.code q.code
  | .diff p q => minus p.code q.code
  | .prod p q => mul p.code q.code
  | .power p n => raised p.code n

variable {K : Type*} [Field K] (v : ℕ → K)

def run : SparseForm → K
  | .int n => n
  | .var i _ => v i
  | .plus p q => run p + run q
  | .diff p q => run p - run q
  | .prod p q => run p * run q
  | .power p n => run p ^ n

theorem eval_raised (p : Sum) (n : ℕ) : eval v (raised p n) = eval v p ^ n := by
  induction n with
  | zero => simp [raised,eval,value_one]
  | succ i ih => rw [raised,eval_mul,ih,pow_succ']

theorem eval_code (p : SparseForm) : eval (fun x => v (decode x)) p.code = run v p := by
  induction p with
  | int n => rw [code,eval_emit,value_one,mul_one,eval,add_zero,run]
  | var i hi => exact eval_atom v hi
  | plus p q hp hq => rw [code,eval_add,hp,hq,run]
  | diff p q hp hq => rw [code,eval_minus,hp,hq,run]
  | prod p q hp hq => rw [code,eval_mul,hp,hq,run]
  | power p n hp => rw [code,eval_raised,hp,run]

theorem sound {p q : SparseForm} (h : p.code = q.code) : run v p = run v q := by
  rw [← eval_code,← eval_code,h]

theorem run_add (p q : SparseForm) : run v (p+q) = run v p + run v q := rfl
theorem run_sub (p q : SparseForm) : run v (p-q) = run v p - run v q := rfl
theorem run_mul (p q : SparseForm) : run v (p*q) = run v p * run v q := rfl
theorem run_pow (p : SparseForm) (n : ℕ) : run v (p^n) = run v p ^ n := rfl
theorem run_neg (p : SparseForm) : run v (-p) = -run v p := by
  change run v (.int 0) - run v p = _
  simp [run]
theorem run_nat (i : ℕ) : run v (OfNat.ofNat i) = (i:K) := by
  change run v (.int i) = _
  simp [run]

end SparseForm
end J2.Check
