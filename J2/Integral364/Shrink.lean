module

public import J2.Integral364.Integral

/-! # Differential equations at the scale of a pair of merging triple roots -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial
open scoped Classical

open Good IsLocalRing
variable {K : Type*} [Field K] {R : ValuationSubring K} {A B E T W : K[X]}
    {a b c d z u v w J : K} {i j n m : ℕ}
    {F G H U V M : (ResidueField R)[X]} {r s t : ResidueField R}
open GD

theorem Primitive.shrink (h : Primitive A B E) (hd : d ≠ 0) (v : K) :
    let U := resize 6 d A
    let V := resize 8 d B
    let D := C v*Good.dilate d⁻¹ E
    4*derivative U*D-U*derivative D = C (v*d⁻¹^11)*V^2 ∧
      3*derivative V*D-V*derivative D = C (v*d⁻¹^11)*U^3 := by
  have h₁ := congrArg (Good.dilate d⁻¹) h.first
  have h₂ := congrArg (Good.dilate d⁻¹) h.second
  have hv (i : ℕ) : C (d⁻¹^11)*C (d^(i+11)) = C (d^i) := by
    rw [← map_mul,pow_add,mul_left_comm,← mul_pow,inv_mul_cancel₀ hd,one_pow,mul_one]
  simp only [map_sub,map_mul,map_pow,map_ofNat] at h₁ h₂
  dsimp only [resize]
  rw [derivative_C_mul,derivative_C_mul,derivative_C_mul,Good.derivative_dilate,
    Good.derivative_dilate,Good.derivative_dilate]
  have h₅ : C (d^6)*C d⁻¹ = C (d^5) := by
    rw [← map_mul,pow_succ,mul_assoc,mul_inv_cancel₀ hd,mul_one]
  have h₇ : C (d^8)*C d⁻¹ = C (d^7) := by
    rw [← map_mul,pow_succ,mul_assoc,mul_inv_cancel₀ hd,mul_one]
  constructor
  · rw [mul_pow,← map_pow,← pow_mul,show 8*2 = 5+11 by decide,map_mul]
    linear_combination C v*C (d^5)*h₁+
      C v*(4*Good.dilate d⁻¹ (derivative A)*Good.dilate d⁻¹ E-Good.dilate d⁻¹ A*Good.dilate d⁻¹ (derivative E))*h₅-
      C v*Good.dilate d⁻¹ B^2*hv 5
  rw [mul_pow,← map_pow,← pow_mul,show 6*3 = 7+11 by decide,map_mul]
  linear_combination C v*C (d^7)*h₂+
    C v*(3*Good.dilate d⁻¹ (derivative B)*Good.dilate d⁻¹ E-Good.dilate d⁻¹ B*Good.dilate d⁻¹ (derivative E))*h₇-
    C v*Good.dilate d⁻¹ A^3*hv 7

theorem loss (he : RedPoly R E H) (h : H.coeff i ≠ 0) (hi : i < 11)
    (hd : Red R d⁻¹ 0) (hv : RedPoly R (C v*Good.dilate d⁻¹ E) M) :
    Red R (v*d⁻¹^11) 0 := by
  have hc := hv.coeff i
  rw [coeff_C_mul,coeff_dilate,mul_left_comm] at hc
  have hz := (hc.divide (he.coeff i) h _ rfl).mul (hd.pow (11-i))
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hi.le,zero_pow (Nat.sub_pos_of_lt hi).ne',mul_zero] at hz
  exact hz

end J2.Integral364
