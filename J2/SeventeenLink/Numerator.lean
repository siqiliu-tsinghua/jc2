module

public import J2.SeventeenLink.Interior

/-! # Both ends of the polynomial numerator of the primitive -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}
variable {Z Y : K[X]}

def numerator (Z : K[X]) :=
  6*(X^2*GD.radial Z)-6*GD.radial Z-33*(X^2*Z)+29*Z

theorem op_formula (Z : K[X]) :
    Seventeen.firstOp ((X^2-1)^2) Z = (X^2-1)^3*numerator Z := by
  unfold Seventeen.firstOp numerator GD.radial
  rw [derivative_pow,map_sub,derivative_pow,derivative_X,derivative_one]
  norm_num [map_ofNat]
  ring

theorem cube_row (Y : K[X]) :
    (X^2-1)^3*Y = X^6*Y-3*(X^4*Y)+3*(X^2*Y)-Y := by ring

theorem square_row (Y : K[X]) :
    (X^2-1)^2*Y = X^4*Y-2*(X^2*Y)+Y := by ring

namespace Inside
variable (h : Inside P F S Z z d n)
include h

theorem factor : coeffX P 1 = X^31*((X^2-1)^3*numerator Z) := by
  rw [h.primitive,op_formula]

theorem top (hn : n ≤ 5) : entry P 1 41 = -21*Z.coeff 2+32*Z.coeff 4 ∧
    entry P 1 43 = -9*Z.coeff 4 := by
  have ht (i : ℕ) (hi : 5 < i) := coeff_eq_zero_of_natDegree_lt ((h.degree.trans hn).trans_lt hi)
  rw [← coeffX_coeff,← coeffX_coeff,h.factor,cube_row]
  norm_num [numerator,coeff_ofNat_mul,coeff_X_pow_mul',GD.radial_coeff,ht]
  constructor <;> ring

variable [CharZero K]

theorem zero : Z.coeff 1 = 0 := by
  have he := h.odd
  rw [← coeffX_coeff,h.factor,cube_row] at he
  norm_num [numerator,coeff_ofNat_mul,coeff_X_pow_mul',GD.radial_coeff] at he
  linear_combination -he/23

theorem initial : (numerator Z).coeff 0 = -F.coeff 1 ∧
    (numerator Z).coeff 1 = 0 ∧
    (numerator Z).coeff 2 = 5/8*F.coeff 1-34*z := by
  have hh := h.high
  rw [← coeffX_coeff,h.factor,cube_row] at hh
  norm_num [coeff_ofNat_mul,coeff_X_pow_mul'] at hh
  have h₀ : (numerator Z).coeff 0 = -F.coeff 1 := by
    norm_num [numerator,coeff_ofNat_mul,coeff_X_pow_mul',GD.radial_coeff,h.base]
  refine ⟨h₀,?_,?_⟩
  · norm_num [numerator,coeff_ofNat_mul,coeff_X_pow_mul',GD.radial_coeff,h.zero]
  · linear_combination -hh+3*h₀

omit [CharZero K] in
theorem relation (hn : n ≤ 5) (a : K)
    (hd : (X*coeffX P 1+12*symbol a (-d)*border P).natDegree ≤ 41) :
    12*d = 21*Z.coeff 2+4*Z.coeff 4 := by
  have hh (i : ℕ) (hi : 41 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  have h₄ := hh 44 (by decide)
  have h₂ := hh 42 (by decide)
  have he : 12*symbol a (-d)*border P = X^34*
      (12*(X^8*symbol a (-d)-4*(X^6*symbol a (-d))+6*(X^4*symbol a (-d))-
        4*(X^2*symbol a (-d))+symbol a (-d))) := by rw [h.first]; ring
  rw [he,coeff_add,coeff_X_mul,coeffX_coeff,(h.top hn).2] at h₄
  rw [he,coeff_add,coeff_X_mul,coeffX_coeff,(h.top hn).1] at h₂
  norm_num [symbol,coeff_ofNat_mul,coeff_X_pow_mul',coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₄ h₂
  linear_combination h₂+4*h₄

end Inside

end J2.SeventeenLink
