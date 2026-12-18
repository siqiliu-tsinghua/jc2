module

public import J2.Fourteen360.Rims

/-! # The two lowest coefficients of the centered cubic vanish -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Polynomial Residue

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

private theorem first (P : Plane K) (z : K) :
    coeffX (center z P) 1 = (coeffX P 1).comp (X+C z) := by
  rw [← border_dx,← border_dx,center,pderiv_subst]
  simp [x,y,border_subst]

private theorem pole_half [CharZero K] (δ : K) :
    (pole δ).comp (X+C (δ/2)) = X^2-C ((δ/2)^2) := by
  have he : C δ = C (δ/2)+C (δ/2) := by rw [← map_add,add_halves]
  rw [pole,mul_comp,sub_comp,X_comp,C_comp,map_pow,he]
  ring

private theorem low {e u : K} (h : border P = (X^2-C e)^3*C u) :
    (slice P 6).coeff 0 = u ∧ (slice P 5).coeff 0 = 0 ∧
    (slice P 4).coeff 0 = -3*e*u ∧ (slice P 3).coeff 0 = 0 := by
  have he : (X^2-C e)^3 = X^6-C (3*e)*X^4+C (3*e^2)*X^2-C (e^3) := by
    simp [map_ofNat]
    ring
  simp only [coeff_zero_eq_eval_zero,slice_border,h,he,coeff_mul_C,coeff_sub,coeff_add,
    coeff_C_mul_X_pow,coeff_X_pow,coeff_C]
  norm_num

private theorem next {e : K} {V : Polynomial K} (h : coeffX P 1 = (X^2-C e)^2*V)
    (hv : V.natDegree ≤ 2) : (slice P 3).coeff 1 = -2*e*(slice P 5).coeff 1 := by
  have he : (X^2-C e)^2*V = X^4*V-C (2*e)*(X^2*V)+C (e^2)*V := by
    simp [map_ofNat]
    ring
  have h₃ := coeff_eq_zero_of_natDegree_lt (show V.natDegree < 3 by omega)
  have h₅ := coeff_eq_zero_of_natDegree_lt (show V.natDegree < 5 by omega)
  rw [slice_coeff,slice_coeff,← coeffX_coeff,← coeffX_coeff,h,he]
  simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow_mul']
  norm_num [h₃,h₅]

private theorem triple_dvd {e u : K} {V : Polynomial K} (h : border P = (X^2-C e)^3*C u)
    (g : coeffX P 1 = (X^2-C e)^2*V) (hv : V.natDegree ≤ 2) : X^2 ∣ triple P := by
  obtain ⟨h₆,h₅,h₄,h₃⟩ := low h
  have ht := next g hv
  apply X_pow_dvd_iff.mpr
  intro i hi
  interval_cases i <;> norm_num [triple,pow_succ,mul_coeff_one,h₆,h₅,h₄,h₃,ht]
  ring

theorem Inverted.triple_dvd [CharZero K] (h : Inverted 3 P δ A) :
    X^2 ∣ triple (output 3 A) := by
  obtain ⟨U,he,hu⟩ := h.factor (by decide : 3+0 = 3)
  obtain ⟨V,hf,hv⟩ := h.factor (by decide : 2+1 = 3)
  have hh : Bound (axis 1) (output 3 A) (↑(6:ℕ)) := by rw [axis1]; exact h.vertical
  have hr := (depress hh (C (δ/2))).2
  rw [translateY,along_C] at hr
  change triple (center (δ/2) (output 3 A)) = _ at hr
  rw [← hr]
  apply Fourteen360.triple_dvd (V := V.comp (X+C (δ/2))) (u := U.coeff 0) (e := (δ/2)^2)
  · rw [border_center,← coeffX_zero,he,mul_comp,pow_comp,pole_half]
    conv_lhs => rhs; rw [eq_C_of_natDegree_eq_zero (show U.natDegree = 0 by omega),C_comp]
  · rw [first,hf,mul_comp,pow_comp,pole_half]
  rw [natDegree_comp,natDegree_X_add_C,mul_one]
  exact hv

end J2.Fourteen360
