module

public import J2.GD.Jet.CubicGap

/-! # Leading terms of the last two remainders of a three-halves jet -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f g s S M U Z : K[X]}
    {q k m u z : ℕ}

/-- The leading terms when the last available square-root coefficient vanishes
and the two remainders in the cubic gap reach the same final degree. -/
structure CubicTop (S M U Z : K[X]) (k m u z q : ℕ) : Prop where
  base : S.eval 0 = 1
  change : M.natDegree ≤ m
  tail : U.natDegree ≤ u
  error : Z.natDegree ≤ z
  relation : M^2-S*U = X^q*Z
  last : U^2-6*M*Z = X^(2*u)*C (-(2/9)*(S.coeff k)^6)
  mtop : M.coeff m = -(S.coeff k)^2
  utop : 3*U.coeff u = 4*(S.coeff k)^3
  ztop : Z.coeff z = -(S.coeff k)^4/3

theorem Jet.cubic_top (hj : Jet 3 2 (3*q+2*u) f g) (hs : Jet 1 2 q f S)
    (hl : S.natDegree ≤ k) (hf : f.natDegree < 2*k) (hg : g.natDegree < 3*k)
    (hq : 0 < q) (hd : 2*u ≤ q) (hm' : m+q = 2*k)
    (hu' : u+2*q = 3*k) (hz' : z+q = 2*m) :
    ∃ M U Z, CubicTop S M U Z k m u z q := by
  obtain ⟨M,hm⟩ := (show X^q ∣ f-S^2 by
    rw [← neg_sub]
    simpa only [pow_one] using dvd_neg.mpr hs.agree)
  have ha := sub_eq_iff_eq_add'.mp hm
  have hb : M.natDegree ≤ m := by
    by_cases h : M = 0
    · simp [h]
    have h₁ := natDegree_sub_le f (S^2)
    rw [hm,natDegree_X_pow_mul _ h,natDegree_pow] at h₁
    omega
  obtain ⟨U,hu⟩ := hj.cubic_tail hs.value hq ha
  obtain ⟨Z,hz,he⟩ := hj.cubic_gap hs.value hd ha hu
  have du : U.natDegree ≤ u := by
    by_cases h : U = 0
    · rw [h,natDegree_zero]; omega
    have h₁ : (8*g-(8*S^3+12*S*X^q*M)).natDegree ≤ 3*k := by
      apply (natDegree_sub_le ..).trans
      refine max_le (natDegree_mul_le.trans ?_) ((natDegree_add_le ..).trans
        (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)))
      · rw [natDegree_ofNat]; omega
      · rw [natDegree_ofNat,natDegree_pow]; omega
      · refine (Nat.add_le_add natDegree_mul_le le_rfl).trans ?_
        have h₂ : (12*S).natDegree ≤ S.natDegree := by
          simpa only [natDegree_ofNat,zero_add] using
            (natDegree_mul_le (p := 12) (q := S))
        rw [natDegree_X_pow]
        omega
    rw [show 8*g-(8*S^3+12*S*X^q*M) = 3*((X^q)^2*U) by linear_combination hu,
      natDegree_mul (by norm_num) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero q X_ne_zero)) h),
      natDegree_ofNat,natDegree_mul (pow_ne_zero _ (pow_ne_zero q X_ne_zero)) h,
      natDegree_pow,natDegree_X_pow] at h₁
    omega
  have dz : Z.natDegree ≤ z := by
    by_cases h : Z = 0
    · simp [h]
    have h₁ := (natDegree_sub_le (M^2) (S*U)).trans (max_le_max le_rfl natDegree_mul_le)
    rw [hz,natDegree_X_pow_mul _ h,natDegree_pow] at h₁
    omega
  have hx : (S*f).natDegree < 3*k := natDegree_mul_le.trans_lt (by omega)
  have hm₁ : M.coeff m = -(S.coeff k)^2 := by
    have e := congrArg (fun y : K[X] => y.coeff (2*k)) ha
    rw [coeff_eq_zero_of_natDegree_lt hf,coeff_add,coeff_pow_of_natDegree_le hl,
      ← hm',coeff_X_pow_mul] at e
    linear_combination -e
  have hu₁ : 3*U.coeff u = 4*(S.coeff k)^3 := by
    have eq : 8*g+4*S^3 = 12*(S*f)+3*(X^(2*q)*U) := by
      rw [Nat.mul_comm 2 q,pow_mul]
      linear_combination hu-12*S*ha
    have e := congrArg (fun y : K[X] => y.coeff (3*k)) eq
    rw [coeff_add,coeff_ofNat_mul,coeff_eq_zero_of_natDegree_lt hg,
      coeff_ofNat_mul,coeff_pow_of_natDegree_le hl,coeff_add,coeff_ofNat_mul,
      coeff_eq_zero_of_natDegree_lt hx,coeff_ofNat_mul,← hu',coeff_X_pow_mul] at e
    linear_combination -e
  have hz₁ : Z.coeff z = -(S.coeff k)^4/3 := by
    have e := congrArg (fun y : K[X] => y.coeff (2*m)) hz
    rw [coeff_sub,coeff_pow_of_natDegree_le hb,show 2*m = k+u by omega,
      coeff_mul_add_eq_of_natDegree_le hl du,show k+u = z+q by omega,coeff_X_pow_mul,hm₁] at e
    linear_combination -e - S.coeff k*hu₁/3
  refine ⟨M,U,Z,hs.value,hb,du,dz,hz,?_,hm₁,hu₁,hz₁⟩
  obtain ⟨V,hv⟩ := he
  have dv : V.natDegree = 0 := by
    by_cases h : V = 0
    · simp [h]
    have hw := (natDegree_sub_le (U^2) (6*M*Z)).trans (max_le_max le_rfl
      (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)))
    rw [hv,natDegree_X_pow_mul _ h,natDegree_pow,natDegree_ofNat] at hw
    omega
  have hw := congrArg (fun y : K[X] => y.coeff (2*u)) hv
  have hv₀ : (X^(2*u)*V).coeff (2*u) = V.coeff 0 := by
    simpa using coeff_X_pow_mul V (2*u) 0
  rw [coeff_sub,coeff_pow_of_natDegree_le du,mul_assoc,coeff_ofNat_mul,hv₀,
    show 2*u = m+z by omega,coeff_mul_add_eq_of_natDegree_le hb dz,hm₁,hz₁,
    show U.coeff u = 4/3*(S.coeff k)^3 by linear_combination hu₁/3] at hw
  rw [hv,eq_C_of_natDegree_eq_zero dv,show V.coeff 0 = -(2/9)*(S.coeff k)^6 by
    linear_combination -hw]

end J2.GD
