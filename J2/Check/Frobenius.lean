module

public import J2.Check.Modular

/-! # Checking modular powers and Bézout identities for a univariate input

The variable has label 2. Each step gives the remainder of the half
power and a quotient. No degree assumption is needed by the checker.
-/

@[expose] public section
namespace J2.Check

abbrev Chain := List (Sum × Sum)

def minus (f g : Sum) := add f (times (1,-1) g)

def squareStep (n : ℕ) (s : Sum) := times (2^(n%2),1) (mul s s)

def powerCheck (p : ℕ) (f : Sum) : ℕ → Sum → Chain → Bool
  | n, r, [] => n == 1 && r == [(2,1)]
  | n, r, (s,q)::cs =>
    modZero p (minus (minus (squareStep n s) r) (mul q f)) && powerCheck p f (n/2) s cs

def noFixed (p n : ℕ) (f r a b : Sum) (cs : Chain) :=
  powerCheck p f (p^n) r cs &&
    modZero p (minus (add (mul a (minus r [(2,1)])) (mul b f)) [(1,1)])

variable {K : Type*} [Field K] {σ : ℕ → K} {p n : ℕ} {f r a b : Sum} {cs : Chain}

theorem eval_minus (σ : ℕ → K) (f g : Sum) :
    eval σ (minus f g) = eval σ f - eval σ g := by
  simp [minus,eval_add,eval_times,value_one,sub_eq_add_neg]

theorem eval_squareStep (h : eval σ r = value σ 2^(n/2)) :
    eval σ (squareStep n r) = value σ 2^n := by
  rw [squareStep,eval_times,value_pow,eval_mul,h,Int.cast_one,one_mul,
    ← pow_add,← two_mul,← pow_add,Nat.mod_add_div]

variable [CharP K p]

theorem eval_powerCheck (h : eval σ f = 0) (he : powerCheck p f n r cs = true) :
    eval σ r = value σ 2^n := by
  induction cs generalizing n r with
  | nil =>
    rw [powerCheck,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at he
    rw [he.1,he.2,eval,eval,Int.cast_one,one_mul,add_zero,pow_one]
  | cons t cs ih =>
    obtain ⟨s,q⟩ := t
    rw [powerCheck,Bool.and_eq_true] at he
    have hx := eval_modZero (σ := σ) he.1
    rw [eval_minus,eval_minus,eval_mul,h,mul_zero,sub_zero,sub_eq_zero] at hx
    exact hx.symm.trans (eval_squareStep (ih he.2))

theorem eval_noFixed (h : eval σ f = 0) (he : noFixed p n f r a b cs = true) :
    value σ 2^(p^n) ≠ value σ 2 := by
  rw [noFixed,Bool.and_eq_true] at he
  intro hx
  have hh := eval_modZero (σ := σ) he.2
  rw [eval_minus,eval_add,eval_mul,eval_mul,eval_minus,h,eval_powerCheck h he.1,hx] at hh
  simp [eval,value_one] at hh

end J2.Check
