module

public import J2.Check.Substitute
public import J2.Check.Rewrite

/-! # Certified power pivots after triangular substitution -/

@[expose] public section
noncomputable section
namespace J2.Check

variable {K : Type*} [Field K] {σ : ℕ → K} {db : Book} {p : Sum}

/-- The residual equation can be a power of the next relation, multiplied
by a monomial already known to be nonzero. -/
def factorRow (db : Book) (p : Sum) (k d m r : ℕ) (a b : ℤ) (f : Fact) : Bool :=
  0 < d && b != 0 &&
    (substitute db k d (add (times (1,a) p) (times (m,b) (powSum (form f) r)))).isEmpty

theorem Holds.factorRow [CharZero K] (h : Holds σ db) (hp : eval σ p = 0) {m : ℕ}
    (hm : value σ m ≠ 0) (k d r : ℕ) (a b : ℤ) (f : Fact)
    (he : Check.factorRow db p k d m r a b f = true) :
    eval σ (form f) = 0 := by
  simp only [Check.factorRow,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.isEmpty_iff] at he
  have hu := h.substitute k d (add (times (1,a) p) (times (m,b) (powSum (form f) r)))
  rw [he.2,eval,eval_add,eval_times,eval_times,eval_powSum,hp,mul_zero,zero_add] at hu
  by_contra hn
  exact mul_ne_zero (Nat.cast_ne_zero.mpr he.1.1.ne')
    (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr he.1.2) hm) (pow_ne_zero _ hn)) hu.symm

theorem Holds.simpleRow [CharZero K] (h : Holds σ db) (hp : eval σ p = 0)
    (d : ℕ) (a b : ℤ) (f : Fact) (he : Check.matchesRow db p 16 d 1 a b f = true) :
    eval σ (form f) = 0 :=
  h.matchesRow hp (by rw [value_one]; exact one_ne_zero) he

theorem Holds.powerRow [CharZero K] (h : Holds σ db) (hp : eval σ p = 0)
    (d r : ℕ) (a b : ℤ) (f : Fact) (he : Check.factorRow db p 16 d 1 r a b f = true) :
    eval σ (form f) = 0 :=
  h.factorRow hp (by rw [value_one]; exact one_ne_zero) 16 d r a b f he

theorem once (σ : ℕ → K) {f : Fact} (h : eval σ (form f) = 0) : Holds σ [f] :=
  (start σ).cons h

end J2.Check
