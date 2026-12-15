module

public import J2.TripleSpectrum.Depress
public import J2.TripleSpectrum.Ratios

/-! # The two zero moments force equal depressed cubic sections -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}
    {f : ℕ → K}

variable [CharZero K]

theorem vanish (h : Regular A B U V z J) (g : Expansion U V H F T f)
    (t : Input A B z J) :
    (coeffX H 2).eval z = (coeffX H 2).eval 0 ∧
    (coeffX H 3+coeffX H 1*coeffX H 2).eval z =
      (coeffX H 3+coeffX H 1*coeffX H 2).eval 0 := by
  have hx := mean (k := 1) h.right h.left.square (g.left h.right.unit)
    (by decide) t.first_moment (by decide)
  have hy := mean (k := 2) h.left h.right (g.right h.right.unit)
    (by decide) t.second_moment (by decide)
  have h₁ := h.even g (by decide : 1 < 10)
  have h₂ := h.even g (by decide : 2 < 10)
  have h₃ := h.even g (by decide : 3 < 10)
  have he : (coeffX H 2).eval z = (coeffX H 2).eval 0 := by
    rw [first_row,Mean] at hx
    simp only [eval_add,eval_C,← h₂] at hx
    apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
    linear_combination hx
  refine ⟨he,?_⟩
  rw [second_row g.unit,Mean] at hy
  simp only [eval_add,eval_mul,eval_C,eval_ofNat,← h₁,← h₂,← h₃,he] at hy ⊢
  apply mul_left_cancel₀ (show (4:K) ≠ 0 by norm_num)
  linear_combination hy

theorem Input.impossible [IsAlgClosed K] (t : Input A B z J) : False := by
  obtain ⟨U,V,h⟩ := t.toFrame.regular
  obtain ⟨H,T,f,g⟩ := expansion h.left.unit h.source_scaled
  exact (vanish h g t).elim (conflict h g)

end J2.TripleSpectrum
