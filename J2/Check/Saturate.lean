module

public import J2.Check.Modular

/-! # Modular ideal membership after cancelling a fixed nonzero monomial -/

@[expose] public section
namespace J2.Check

/-- The verifier accepts an identity x q = ∑ aᵢ pᵢ in characteristic p.
Each multiplier in the grouped sum consists of a coefficient and a monomial. -/
def modCancel (p x : ℕ) (ps : List Sum) (q : Sum) (steps : Groups) : Bool :=
  modZero p (add (times (x,-1) q) (grouped ps steps))

variable {K : Type*} [Field K] {σ : ℕ → K} {p x : ℕ} {ps : List Sum} {q : Sum} {g : Groups}

theorem Zeroes.cancel [CharP K p] (h : Zeroes σ ps) (hx : value σ x ≠ 0)
    (he : modCancel p x ps q g = true) : Zeroes σ (q::ps) := by
  apply h.cons
  have hh := eval_modZero (σ := σ) (q := add (times (x,-1) q) (Check.grouped ps g)) he
  rw [eval_add,eval_times,h.grouped,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hx)

theorem Zeroes.impossible (h : Zeroes σ ([(1,1)]::ps)) : False := by
  have hh := h _ List.mem_cons_self
  simp [eval,value_one] at hh

end J2.Check
