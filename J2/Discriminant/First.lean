module

public import J2.Discriminant.Variation

/-! # The affine first variation and the two free coefficients at weight two -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Discriminant
open GD

variable {K : Type*} [Field K] {A B T N p q W Z D H F I : Polynomial K}
  {J s u L c : K} {m k n : ℕ}

variable [CharZero K]

omit [CharZero K] in
theorem Angle.first_ne (h : Angle A B J) : A.coeff 1 ≠ 0 := by
  have he := h.eqn
  have hh := congrArg (fun p : Polynomial K => p.coeff 1) he
  rw [mul_assoc,mul_assoc (3:Polynomial K)] at hh
  norm_num [coeff_sub,coeff_ofNat_mul,TwoRoots.coeff_one_mul,coeff_derivative,h.za,h.zb] at hh
  intro hn
  exact h.ne (by simpa [hn] using hh.symm)

theorem Angle.first_hom (h : Angle A B J) (hp : p.natDegree ≤ A.natDegree)
    (hz : p.coeff 0 = 0) (he : Linear 4 A B p q) :
    ∃ s c : K, p = C s*(X*derivative A-A) ∧
      2*q = C s*(2*X*derivative B-3*B)+C c*A := by
  have hl : theta 4 2 A (A^2) = 0 := by
    rw [theta_eq,derivative_pow]
    push_cast
    rw [map_ofNat]; ring
  obtain ⟨a,b,c,hn,ht⟩ := h.parameter hp he (pow_ne_zero 2 h.na)
    (by rw [natDegree_pow]; omega) (by simp [hl]) (by simp [coeff_zero_eq_eval_zero,
      show A.eval 0 = 0 by rw [← coeff_zero_eq_eval_zero,h.za]])
  rw [theta_add,theta_scale,hl,theta_eq] at ht
  simp only [map_add,derivative_mul,derivative_C,derivative_X,derivative_pow] at ht
  push_cast at ht
  rw [map_ofNat] at ht
  have hh : 4*X*p = 4*C a*X^2*derivative A-4*C a*X*A+4*C b*X*derivative A-2*C b*A := by
    apply mul_left_cancel₀ (X_ne_zero (R := K))
    linear_combination -ht
  have hb : b = 0 := by
    have hw := congrArg (fun f : Polynomial K => f.coeff 1) hh
    simp only [mul_assoc,pow_two] at hw
    norm_num [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_X_mul,coeff_derivative,h.za,hz] at hw
    apply mul_right_cancel₀ h.first_ne
    linear_combination -hw/2
  rw [hb,map_zero] at ht hn
  have h₁ : p = C a*(X*derivative A-A) := by
    apply mul_left_cancel₀ (mul_ne_zero (show (4:Polynomial K) ≠ 0 by norm_num)
      (pow_ne_zero 2 X_ne_zero))
    linear_combination -ht
  refine ⟨a,J*c,h₁,?_⟩
  rw [h₁] at hn
  apply mul_left_cancel₀ h.na
  rw [map_mul]
  linear_combination hn-C a*X*h.eqn

theorem Angle.first (h : Angle A B J) (hp : D.natDegree ≤ A.natDegree)
    (hz : D.coeff 0 = u*A.coeff 1)
    (he : D*derivative B+2*A*derivative H-3*derivative D*B-2*derivative A*H = C (J*u)) :
    ∃ s c : K, D = (C s*X+C u)*derivative A-C s*A ∧
      2*H = 2*(C s*X+C u)*derivative B-3*C s*B+C c*A := by
  have hd : (D-C u*derivative A).natDegree ≤ A.natDegree :=
    (natDegree_sub_le ..).trans (max_le hp ((natDegree_C_mul_le ..).trans
      (by rw [natDegree_derivative]; omega)))
  have hl : Linear 4 A B (D-C u*derivative A) (H-C u*derivative B) := by
    have hh := congrArg derivative h.eqn
    unfold Linear
    simp only [map_sub,derivative_mul,derivative_C,derivative_X,derivative_ofNat] at hh ⊢
    rw [map_mul] at he
    push_cast
    linear_combination he-C u*hh
  obtain ⟨s,c,hs,hc⟩ := h.first_hom hd (by simp [coeff_sub,coeff_derivative,hz]) hl
  exact ⟨s,c,by linear_combination hs,by linear_combination hc⟩

theorem Angle.second_hom (h : Angle A B J) (hp : p.natDegree ≤ A.natDegree)
    (he : Linear 3 A B p q) :
    ∃ j b c : K, 3*X*p = (3*C j*X^2+3*C b*X)*derivative A -
      (4*C j*X+2*C b)*A+C c*X := by
  have hl : theta 3 2 A B = -C J*X^2 := by
    rw [theta_eq]
    push_cast
    linear_combination -X*h.eqn
  obtain ⟨j,b,c,hn,ht⟩ := h.parameter hp he h.nb h.db
    (by rw [hl,← map_neg]; exact (natDegree_C_mul_le ..).trans (by simp)) h.zb
  rw [theta_add,theta_scale,hl,theta_eq] at ht
  simp only [map_add,derivative_mul,derivative_C,derivative_X,derivative_pow] at ht
  push_cast at ht
  rw [map_ofNat] at ht
  refine ⟨j,b,-c*J,?_⟩
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  rw [map_mul,map_neg]
  linear_combination -ht

end J2.Discriminant
