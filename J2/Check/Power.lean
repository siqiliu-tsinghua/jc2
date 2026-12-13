module

public import J2.Check.Arithmetic

/-! # Repeated squaring between reductions -/

@[expose] public section
namespace J2.Check

variable {K : Type*} [Field K] {σ : ℕ → K}
    {p q : Fraction} {x : K} {m n : ℕ}

theorem Rep.joinPow (h : Rep σ p (x^m)) (g : Rep σ q (x^n)) :
    Rep σ (p.prod q) (x^(m+n)) := by
  rw [pow_add]
  exact h.mul g

theorem Rep.first (h : Rep σ p x) : Rep σ p (x^1) := by simpa using h

end J2.Check
