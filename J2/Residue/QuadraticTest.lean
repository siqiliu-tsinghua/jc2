module

public import J2.Residue.Drift

/-! # A quadratic test supported away from a drifting center -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {a b : ℕ} {w : K}

/-- Cancel the first three terms of a moving center with a polynomial of
weight two. At the origin the same test is a unit of value one. -/
theorem quadratic_test (hw : w ≠ 0) (α : K) (F : Polynomial K) (ha : 3*b ≤ a) :
    ∃ G : Plane K, Bound (dir 1 2) G 2 ∧ (border G).eval 0 = 1 ∧
      x K^(3*b) ∣ test a b w α (zoom a b (along F)) G := by
  let G := 1-C w⁻¹*(y K-C α*x K-C (F.eval 0)*x K^2)
  refine ⟨G,?_,?_,?_⟩
  · have hx : Bound (dir 1 2) (x K) 1 := bound_x _ _
    have hy : Bound (dir 1 2) (y K) 2 := bound_y _ _
    have hu : Bound (dir 1 2) (1 : Plane K) 2 := by
      simpa using (bound_C (dir 1 2) (1 : K)).mono (by decide : (0:ℤ) ≤ 2)
    exact hu.sub (((hy.sub ((hx.C_mul α).mono (by decide))).sub
      ((hx.pow 2).C_mul _)).C_mul _)
  · simp [G]
  obtain ⟨R,hR⟩ : Polynomial.X ∣ F-Polynomial.C (F.eval 0) :=
    Polynomial.X_dvd_iff.mpr (by simp [Polynomial.coeff_zero_eq_eval_zero])
  have he := congrArg (zoom a b) (congrArg along hR)
  simp only [map_sub,map_mul,along_C,along_X,zoom,subst_x,subst_C] at he
  obtain ⟨q,hq⟩ := pow_dvd_pow (x K) ha
  refine ⟨-C w⁻¹*(q*y K+zoom a b (along R)),?_⟩
  have hu : C w⁻¹*C w = (1 : Plane K) := by rw [← map_mul,inv_mul_cancel₀ hw,map_one]
  simp only [G,test,zoom,map_sub,map_one,map_mul,map_pow,subst_x,subst_y,subst_C]
  rw [hq,show 3*b = 2*b+b by omega,pow_add] at he
  rw [hq,show 3*b = 2*b+b by omega,pow_add,← pow_mul,mul_comm b 2]
  linear_combination -hu - C w⁻¹*x K^(2*b)*he

end J2.Residue
