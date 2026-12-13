module

public import J2.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Tactic.LinearCombination

/-!
# Exact arithmetic for sparse polynomial certificates

A monomial is coded by a natural number, with a separate prime for
each indeterminate. Its value is multiplicative by prime factorization.
The special code zero has value zero. No canonical form is assumed
in the proofs of the operations. A canonical input makes them fast.
-/

@[expose] public section
namespace J2.Check

abbrev Term := ℕ × ℤ
abbrev Sum := List Term

variable {K : Type*} [CommRing K]

def value (σ : ℕ → K) (m : ℕ) : K :=
  if m = 0 then 0 else (m.primeFactorsList.map σ).prod

theorem value_one (σ : ℕ → K) : value σ 1 = 1 := by simp [value]
theorem value_prime (σ : ℕ → K) {m : ℕ} (hp : Nat.Prime m) : value σ m = σ m := by
  simp [value,hp.ne_zero,Nat.primeFactorsList_prime hp]

theorem value_mul (σ : ℕ → K) (m n : ℕ) : value σ (m*n) = value σ m * value σ n := by
  by_cases hm : m = 0
  · simp [value,hm]
  by_cases hn : n = 0
  · simp [value,hn]
  simp only [value,ite_eq_right hm,ite_eq_right hn,ite_eq_right (Nat.mul_ne_zero hm hn)]
  rw [((Nat.perm_primeFactorsList_mul hm hn).map σ).prod_eq,List.map_append,List.prod_append]

def eval (σ : ℕ → K) : Sum → K
  | [] => 0
  | (m,a)::p => a*value σ m + eval σ p

def emit (m : ℕ) (a : ℤ) (p : Sum) := if a == 0 then p else (m,a)::p

def join (x : Term) (p : Sum) (f : Sum → Sum) : Sum → Sum
  | [] => x::p
  | y::q =>
    if x.1 < y.1 then x::f (y::q)
    else if x.1 == y.1 then emit x.1 (x.2+y.2) (f q)
    else y :: join x p f q

def add : Sum → Sum → Sum
  | [] => id
  | x::p => join x p (add p)

def times (x : Term) (p : Sum) : Sum :=
  if x.2 == 0 then [] else p.map fun y => (x.1*y.1,x.2*y.2)

def mul : Sum → Sum → Sum
  | [], _ => []
  | x::p, q => add (times x q) (mul p q)

variable (σ : ℕ → K)

theorem eval_emit (m : ℕ) (a : ℤ) (p : Sum) :
    eval σ (emit m a p) = a*value σ m + eval σ p := by
  simp only [emit,beq_iff_eq]
  split
  · subst a; simp
  · rfl

theorem eval_join (x : Term) (p : Sum) (f : Sum → Sum)
    (h : ∀ q, eval σ (f q) = eval σ p + eval σ q) (q : Sum) :
    eval σ (join x p f q) = eval σ (x::p) + eval σ q := by
  obtain ⟨m,a⟩ := x
  induction q with
  | nil => simp [join,eval]
  | cons y q ih =>
    obtain ⟨n,b⟩ := y
    rw [join]
    simp only [beq_iff_eq]
    split
    · rw [eval,h,eval,eval]; ring
    · split
      · subst n; rw [eval_emit,h,eval,eval,Int.cast_add]; ring
      · rw [eval,ih,eval,eval]; ring

theorem eval_add (p q : Sum) : eval σ (add p q) = eval σ p + eval σ q := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons x p ih => rw [add,eval_join σ _ _ _ ih]

theorem eval_times (m : ℕ) (a : ℤ) (p : Sum) :
    eval σ (times (m,a) p) = a*value σ m*eval σ p := by
  simp only [times,beq_iff_eq]
  split
  · subst a; simp [eval]
  induction p with
  | nil => simp [eval]
  | cons x p ih =>
    obtain ⟨n,b⟩ := x
    rw [List.map_cons,eval,ih,eval,value_mul,Int.cast_mul]; ring

theorem eval_mul (p q : Sum) : eval σ (mul p q) = eval σ p * eval σ q := by
  induction p with
  | nil => simp [mul,eval]
  | cons x p ih =>
    obtain ⟨m,a⟩ := x
    rw [mul,eval_add,eval_times,ih,eval,add_mul]

end J2.Check
