module

public import J2.Twenty345.Variation.Angle
public import J2.Twenty345.Spot

/-! # The two small rows of a test monomial at a triple point -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {A B p q W : K[X]}
  {J u v a b c z : K} {P Q U V G H R : Plane K} {m i n : ℕ}

theorem base (ha : A.natDegree = 6) (ht : A.coeff 6 = u^2)
    (h : EndScale A B u J a) : Amplitude A B (3*a^2*u/4) := by
  let R := B % A
  have hr : R.natDegree < 6 := by
    rw [← ha]; exact natDegree_mod_lt _ (by omega)
  have hl : R.degree < 6 := degree_le_natDegree.trans_lt (by exact_mod_cast hr)
  have hd : A ∣ B-R := ⟨B/A, by
    have := EuclideanDomain.mod_add_div B A
    unfold R
    linear_combination -this⟩
  have he := h.base (R := R) (w := 1) ha hl (div_mul_cancel₀ _ (pow_ne_zero 2 h.unit)).symm (by simpa using hd)
  refine ⟨R,by omega,?_,hd⟩
  rw [ha,← coeff_natDegree,ha,ht]
  exact (div_eq_iff (pow_ne_zero 2 h.unit)).mp (by simpa using he :
    R.coeff 5/u^2 = 3*a^2*u/4)

omit [CharZero K] in
theorem power (z a : K) (T : Plane K) (j : ℕ) :
    let W := test 3 2 z a T (y K^j)
    coeffX W 1 = 0 ∧ coeffX W 2 = C (a*(derivative (X^j)).eval z) := by
  have hc (n i : ℕ) (v : K) :
      coeffX (x K^n*MvPolynomial.C v) i = if i = n then C v else 0 := by
    rw [← vertical_C,coeffX_x_vertical]
  let S := test 3 2 z a T
  have h₀ : border (S (y K)) = C z := by simp [S,test]
  have hd : x K^3 ∣ S (y K) - (x K^0*MvPolynomial.C z+x K^2*MvPolynomial.C a) := by
    refine ⟨y K+x K*T,?_⟩
    simp only [S,test,subst_y]
    ring
  have h₁ := coeffX_eq hd (by decide : 1 < 3)
  have h₂ := coeffX_eq hd (by decide : 2 < 3)
  simp only [coeffX_add,hc] at h₁ h₂
  norm_num at h₁ h₂
  change coeffX (S (y K^j)) 1 = 0 ∧ coeffX (S (y K^j)) 2 = _
  induction j with
  | zero =>
    simp only [pow_zero,map_one,derivative_one,eval_zero,mul_zero,map_zero]
    rw [show (1 : Plane K) = x K^0*MvPolynomial.C 1 by simp,hc,hc]
    simp
  | succ j ih =>
    have he : border (S (y K^j)) = C (z^j) := by rw [map_pow,map_pow,h₀,map_pow]
    rw [pow_succ,map_mul,first_product,he,ih.1,h₁,zero_mul,mul_zero,zero_add,
      next_product (.inr rfl) (fun _ => .inl ih.1),he,h₂,h₀,ih.2,pow_succ,derivative_mul]
    simp only [derivative_X,eval_add,eval_mul,eval_pow,eval_X,eval_one,map_add,map_mul,map_one,true_and]
    ring

end J2.Twenty345.Variation
