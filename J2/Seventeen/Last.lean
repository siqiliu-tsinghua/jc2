module

public import J2.Seventeen.Sixth

/-! # Leading coefficients of the shortened eighth-order remainder -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial GD

variable {K : Type*} [Field K] {f g s S M U Z : Polynomial K}

theorem Gap.leading (h : Gap f g S M U Z 8) (p : Pair f g) :
    M.coeff 4 = -(S.coeff 6)^2 ∧ 3*U.coeff 2 = 4*(S.coeff 6)^3 ∧
      Z.coeff 0 = (M.coeff 4)^2-S.coeff 6*U.coeff 2 := by
  have hs : S.natDegree ≤ 6 := by have := h.small; omega
  have hu : U.natDegree ≤ 2 := by have := h.tail; omega
  have hx : (S*f).natDegree < 18 := natDegree_mul_le.trans_lt (by rw [p.first]; omega)
  have ha := congrArg (fun y : K[X] => y.coeff (2*6)) h.first
  rw [coeff_eq_zero_of_natDegree_lt (by rw [p.first]; decide),coeff_add,
    coeff_pow_of_natDegree_le hs,show 2*6 = 4+8 by decide,coeff_X_pow_mul] at ha
  have he : 8*g+4*S^3 = 12*(S*f)+3*(X^16*U) := by
    rw [show 16 = 8*2 by decide,pow_mul]
    linear_combination h.second-12*S*h.first
  have hb := congrArg (fun y : K[X] => y.coeff (3*6)) he
  rw [coeff_add,coeff_ofNat_mul,coeff_eq_zero_of_natDegree_lt (by rw [p.second]; decide),
    coeff_ofNat_mul,coeff_pow_of_natDegree_le hs,coeff_add,coeff_ofNat_mul,
    coeff_eq_zero_of_natDegree_lt hx,coeff_ofNat_mul,show 3*6 = 2+16 by decide,
    coeff_X_pow_mul] at hb
  have hc := congrArg (fun y : K[X] => y.coeff (2*4)) h.third
  rw [coeff_sub,coeff_pow_of_natDegree_le h.change,show 2*4 = 6+2 by decide,
    coeff_mul_add_eq_of_natDegree_le hs hu,show 6+2 = 0+8 by decide,coeff_X_pow_mul] at hc
  exact ⟨by linear_combination -ha,by linear_combination -hb,hc.symm⟩

theorem Gap.last (h : Gap f g S M U Z 8) :
    ∃ v : K, U^2-6*M*Z = X^4*C v ∧ v = (U.coeff 2)^2-6*M.coeff 4*Z.coeff 0 := by
  have hu : U.natDegree ≤ 2 := by have := h.tail; omega
  have hz : Z.natDegree = 0 := by have := h.error; omega
  obtain ⟨V,hv⟩ := (show X^4 ∣ U^2-6*M*Z from h.fourth)
  have hd : V.natDegree = 0 := by
    by_cases he : V = 0
    · simp [he]
    have hw := (natDegree_sub_le (U^2) (6*M*Z)).trans (max_le_max le_rfl
      (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)))
    rw [hv,natDegree_X_pow_mul _ he,natDegree_pow,natDegree_ofNat,hz] at hw
    have := h.change
    omega
  refine ⟨V.coeff 0,by rw [← eq_C_of_natDegree_eq_zero hd,hv],?_⟩
  have hw := congrArg (fun y : K[X] => y.coeff (2*2)) hv
  rw [coeff_sub,coeff_pow_of_natDegree_le hu,mul_assoc,coeff_ofNat_mul,
    show 2*2 = 4+0 by decide,coeff_mul_add_eq_of_natDegree_le h.change hz.le,
    show 4+0 = 0+4 by decide,coeff_X_pow_mul] at hw
  linear_combination -hw

end J2.Seventeen
