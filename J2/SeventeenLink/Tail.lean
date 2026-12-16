module

public import J2.SeventeenLink.Scale

/-! # The degree-seven clock forces the two residual double roots to be opposite -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}

open Seventeen GD

omit [CharZero K] in
theorem normalized_tail (h : Tail f F) (h₁ : F.coeff 1 = 0) (ho : f.rootMultiplicity 1 = 2) :
    ∃ b : K, F.coeff 2 = F.coeff 0*(b-3) ∧ F.coeff 3 = F.coeff 0*(2-2*b) ∧
      F.coeff 4 = F.coeff 0*b := by
  rw [h.factor,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) h.monic.ne_zero),
    rootMultiplicity_eq_zero (by simp [IsRoot]),zero_add] at ho
  obtain ⟨T,hT,_⟩ := order_factor h.monic.ne_zero 1
  rw [ho] at hT
  have ha : F.eval 1 = 0 := by rw [hT]; simp
  have hb : (derivative F).eval 1 = 0 := by rw [hT,derivative_mul,derivative_pow]; simp
  have hf := F.as_sum_range_C_mul_X_pow' (n := 5) (by rw [h.degree];decide)
  rw [hf] at ha hb
  norm_num [Finset.sum_range_succ,h₁,h.top,derivative_mul,derivative_pow] at ha hb
  refine ⟨(F.coeff 0)⁻¹,?_,?_,?_⟩
  · linear_combination 3*ha-hb-mul_inv_cancel₀ h.unit
  · linear_combination hb-2*ha+2*mul_inv_cancel₀ h.unit
  rw [h.top,mul_inv_cancel₀ h.unit]

set_option maxHeartbeats 1300000 in
theorem tail_square (h : Tail f F) (e : Clock 2 6 f S 1)
    (hd : f.natDegree = 21) (h₁ : F.coeff 1 = 0) (ho : f.rootMultiplicity 1 = 2) :
    F = (X^2-1)^2 := by
  obtain ⟨b,h₂,h₃,h₄⟩ := normalized_tail h h₁ ho
  have hs : S.natDegree ≤ 7 := by
    by_contra! hgt
    have := e.degree (by omega) (by omega)
    omega
  have hu (i : ℕ) (hi : 4 < i) : F.coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [h.degree]; exact hi)
  have hv (i : ℕ) (hi : 7 < i) : S.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hc (n : ℕ) := congrArg (fun P : K[X] => P.coeff n) (h.clock e)
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul] at hc
  have hw : S.coeff 0 = 0 := by
    have hx := hc 0
    norm_num [convolution,Finset.sum_range_succ,radial_coeff] at hx
    exact hx.resolve_left h.unit
  have hq (n : ℕ) := hc (n+1)
  simp only [coeff_X_mul] at hq
  have e1 := hq 0
  have e2 := hq 1
  have e3 := hq 2
  have e4 := hq 3
  have e5 := hq 4
  have e6 := hq 5
  have e7 := hq 6
  have e8 := hq 7
  have e9 := hq 8
  norm_num [convolution,Finset.sum_range_succ,radial_coeff,h₁,h₂,h₃,h₄,hw,
    hu 5 (by decide),hu 6 (by decide),hu 7 (by decide),hu 8 (by decide),hu 9 (by decide),
    hv 8 (by decide),hv 9 (by decide)] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  have w1 : S.coeff 1 = 1/28 := by
    apply mul_left_cancel₀ h.unit
    linear_combination e1/28
  simp only [w1] at e2 e3 e4 e5 e6 e7 e8 e9
  have w2 : S.coeff 2 = 0 := by
    apply mul_left_cancel₀ h.unit
    linear_combination e2/22
  simp only [w2] at e3 e4 e5 e6 e7 e8 e9
  have w3 : S.coeff 3 = -(b-3)/112 := by
    apply mul_left_cancel₀ h.unit
    linear_combination e3/16
  simp only [w3] at e4 e5 e6 e7 e8 e9
  have w4 : S.coeff 4 = 3*(b-1)/70 := by
    apply mul_left_cancel₀ h.unit
    linear_combination e4/10
  simp only [w4] at e5 e6 e7 e8 e9
  have w5 : S.coeff 5 = (5*b^2-38*b+45)/112 := by
    apply mul_left_cancel₀ h.unit
    linear_combination e5/4
  simp only [w5] at e6 e7 e8 e9
  have w6 : S.coeff 6 = 139*(b-3)*(b-1)/280 := by
    apply mul_left_cancel₀ h.unit
    linear_combination e6/(-2)
  simp only [w6] at e7 e8 e9
  have w7 : S.coeff 7 = (25*b^3-376*b^2+1032*b-771)/560 := by
    apply mul_left_cancel₀ h.unit
    linear_combination e7/(-8)
  simp only [w7] at e8 e9
  have h₈ : (b-1)*(b^2+16*b+9) = 0 := by
    apply mul_left_cancel₀ h.unit
    linear_combination 10*e8
  have h₉ : (b-1)*(5*b^3+11*b^2+b-129) = 0 := by
    apply mul_left_cancel₀ h.unit
    linear_combination -28*e9
  obtain rfl : b = 1 := by
    linear_combination ((1325*b^2+2300*b-3173)*h₈-(265*b+4117)*h₉)/502536
  rw [h.top,mul_one] at h₄
  rw [F.as_sum_range_C_mul_X_pow' (n := 5) (by rw [h.degree];decide)]
  norm_num [Finset.sum_range_succ,h₁,h₂,h₃,h.top,← h₄,map_ofNat]
  ring

end J2.SeventeenLink
