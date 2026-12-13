module

public import J2.TwoTwenty.Transfer

/-! # Separating the fifth-power kernel before reading the ten remaining coefficients -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {a c : K} {k b T Z : Polynomial K}

local notation "D" => GD.radial

theorem kernel (k : Polynomial K) (L : K) :
    k*D (C L*k^5)-5*D k*(C L*k^5) = 0 := by
  rw [D_const,show (5:ℕ) = 4+1 by rfl,D_power]
  push_cast
  ring

theorem Root.split [CharZero K] (h : Root k a c b T) :
    ∃ Z, T = C (T.coeff 0)*k^5+X^21*Z := by
  have hv : X^21 ∣ k*D T-5*D k*T := by
    have hh := (pow_dvd_pow X (by decide : 21 ≤ 31)).trans h.variance
    exact (dvd_add_left (dvd_mul_right _ _)).mp hh
  have hk : X^21 ∣ operator 1 5 0 k (T-C (T.coeff 0)*k^5) := by
    rw [show operator 1 5 0 k (T-C (T.coeff 0)*k^5) = k*D T-5*D k*T by
      rw [operator,show D (T-C (T.coeff 0)*k^5) = D T-D (C (T.coeff 0)*k^5) by
        rw [GD.radial,map_sub,mul_sub]; rfl]
      push_cast
      linear_combination -kernel k (T.coeff 0)]
    exact hv
  obtain ⟨Z,hZ⟩ := operator_low (by decide : 0 < 1) (by rw [coeff_zero_eq_eval_zero,h.unit]) hk
    (by intro; simp [coeff_zero_eq_eval_zero,h.unit])
  exact ⟨Z,sub_eq_iff_eq_add'.mp hZ⟩

def ten (k Z : Polynomial K) (a c : K) :=
  k*(D Z+21*Z)-5*D k*Z+correction c k (horizontal a) (verticalPart a)

theorem Root.ten (h : Root k a c b T) {L : K} (he : T = C L*k^5+X^21*Z) :
    X^10 ∣ TwoTwenty.ten k Z a c := by
  have hv := h.variance
  rw [he,show D (C L*k^5+X^21*Z) = D (C L*k^5)+D (X^21*Z) by
    rw [GD.radial,map_add,mul_add]; rfl,D_mul (X^21),D_X_pow] at hv
  apply (mul_dvd_mul_iff_left (pow_ne_zero 21 (X_ne_zero (R := K)))).mp
  rw [← pow_add]
  convert hv using 1
  unfold TwoTwenty.ten
  push_cast
  linear_combination -kernel k L

end J2.TwoTwenty
