module

public import J2.Poles.SimpleCube

/-! # The ordinary and cubic residues of a quadratic and cubic terminal pair -/

@[expose] public section
noncomputable section
namespace J2.ThreeCycle
open Polynomial Residue

variable {K : Type*} [Field K] {A B R S : Polynomial K} {a b c d J v w : K}

theorem reduce (ha : A.natDegree = 2) (hd : R.degree < 2)
    (hr : A ∣ B-R) (ht : A ∣ C c*B-C d*X) :
    C c*R = C d*X := by
  have hh : A ∣ C c*R-C d*X := by
    rw [show C c*R-C d*X = (C c*B-C d*X)-C c*(B-R) by ring]
    exact dvd_sub ht (dvd_mul_of_dvd_right hr _)
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_natDegree_lt hh
  rw [ha]
  have he : R.natDegree < 2 := by
    by_cases h : R = 0
    · simp [h]
    exact (natDegree_lt_iff_degree_lt h).mpr hd
  exact natDegree_sub_le _ _ |>.trans_lt (max_lt ((natDegree_C_mul_le ..).trans_lt he)
    ((natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X]; decide)))

theorem cube (hA : A = C a*X^2+C b) (hr : A ∣ B-C v*X) :
    A ∣ C a*B^3-C (-(b*v^3))*X := by
  rw [show C a*B^3-C (-(b*v^3))*X =
      C a*(B^3-(C v*X)^3)+A*(C (v^3)*X) by rw [hA,map_neg,map_mul,map_pow]; ring]
  exact dvd_add (dvd_mul_of_dvd_right (hr.trans (sub_dvd_pow_sub_pow _ _ _)) _) (dvd_mul_right ..)

variable [CharZero K]

theorem equations (hA : A = C a*X^2+C b) (hB : B = C c*X^3+C d*X)
    (he : 2*A*derivative B-3*derivative A*B = C (2*J)) :
    b*d = J ∧ 3*b*c = 2*a*d := by
  have hz := congrArg (fun p : Polynomial K => p.coeff 0) he
  have ht := congrArg (fun p : Polynomial K => p.coeff 2) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_product,coeff_derivative,
    Finset.sum_range_succ] at hz ht
  norm_num [hA,hB,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at hz ht
  exact ⟨by linear_combination hz/2,by linear_combination ht/2⟩

omit [CharZero K] in
theorem scalar (ha : a ≠ 0) (hj : b*d = J) (he : 3*b*c = 2*a*d)
    (hv : 3*a*v = d) (hw : a^2*w = -(b*(v*a)^3)) :
    6*a^3*v^2 = J*c ∧ 3*w = -J*v^2 := by
  subst J d
  constructor
  · linear_combination -a*v*he
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  linear_combination 3*hw

theorem simple (ha : A.natDegree = 2) (hb : B.natDegree = 3)
    (h₁ : A.coeff 1 = 0) (h₀ : B.coeff 0 = 0) (h₂ : B.coeff 2 = 0)
    (he : 2*A*derivative B-3*derivative A*B = C (2*J))
    (hd : R.degree < 2) (hv : R.coeff 1 = v*A.coeff 2) (hr : A ∣ B-R)
    (hd' : S.degree < 2) (hw : S.coeff 1 = w*A.coeff 2) (hs : A ∣ B^3-S) :
    6*A.coeff 2^3*v^2 = J*B.coeff 3 ∧ 3*w = -J*v^2 := by
  have hA : A = C (A.coeff 2)*X^2+C (A.coeff 0) := by
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow' (by omega : A.natDegree < 3)]
    simp [Finset.sum_range_succ,h₁,add_comm]
  have hB : B = C (B.coeff 3)*X^3+C (B.coeff 1)*X := by
    conv_lhs => rw [B.as_sum_range_C_mul_X_pow' (by omega : B.natDegree < 4)]
    simp [Finset.sum_range_succ,h₀,h₂,add_comm]
  have hn : A.coeff 2 ≠ 0 := by
    rw [← ha,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h; rw [h,natDegree_zero] at ha; contradiction)
  obtain ⟨hj,he'⟩ := equations hA hB he
  have hx : A ∣ C (3*A.coeff 2)*B-C (A.coeff 2*B.coeff 1)*X := by
    refine ⟨C (3*B.coeff 3)*X,?_⟩
    have ht := congrArg C he'
    simp only [map_mul,map_ofNat] at ht
    conv_lhs => lhs; rhs; rw [hB]
    conv_rhs => rw [hA]
    simp only [map_mul,map_ofNat]
    linear_combination -X*ht
  have hR := reduce ha hd hr hx
  have hz := congrArg (fun p : Polynomial K => p.coeff 1) hR
  simp only [coeff_C_mul,hv,coeff_X_one,mul_one] at hz
  have hl : 3*A.coeff 2*v = B.coeff 1 := by
    apply mul_left_cancel₀ hn
    linear_combination hz
  have hR' : R = C (v*A.coeff 2)*X := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (mul_ne_zero (by norm_num : (3:K) ≠ 0) hn))
    rw [hR,← mul_assoc,← map_mul]
    congr 2
    exact hz.symm
  rw [hR'] at hr
  have hh := congrArg (fun p : Polynomial K => p.coeff 1) (reduce ha hd' hs (cube hA hr))
  simp only [coeff_C_mul,hw,coeff_X_one,mul_one] at hh
  exact scalar hn hj he' hl (by linear_combination hh)

end J2.ThreeCycle
