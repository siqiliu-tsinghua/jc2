module

public import J2.Check.Projective

/-! # A weight-one coordinate on a projective solution -/

@[expose] public section
noncomputable section
namespace J2.Check

variable {K : Type*} [Field K] {σ : ℕ → K} {w : ℕ → ℕ} {l : List ℕ}
    {k x : ℕ} {ps : List Sum}

/-- On a weighted projective chart, a nonzero coordinate of weight one
can be made equal to one over the same field. -/
theorem Zeroes.normalize (h : Zeroes σ ps) (hg : graded l w k ps)
    (hx : x ∈ l) (hw : w x = 1) (hn : value σ x ≠ 0) :
    ∃ τ : ℕ → K, Zeroes τ ps ∧ value τ x = 1 := by
  simp only [graded,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hg
  let d := (value σ x)⁻¹
  let τ := fun i => σ i*d^(w i)
  have he (i : ℕ) (hi : i ∈ l) : value τ i = value σ i*d^(w i) := by
    rw [value_prime τ (hg.1 _ hi).1,value_prime σ (hg.1 _ hi).1]
  refine ⟨τ,fun p hp => sameWeight_eval he (hg.2 _ hp) (h p hp),?_⟩
  rw [he x hx,hw,pow_one,mul_inv_cancel₀ hn]

end J2.Check
