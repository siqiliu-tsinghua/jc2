module

public import J2.ThreeEightyFour.FourQuotient

/-! # The two leading moments of the squared quotient -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K]
    {P Q H U V R : Plane K} {z w a b c d J : K} {f : K[X]} {i j n : ℕ}
    {p t k m u r : K} {L M : K[X]}

omit [CharZero K] in
theorem Quot.double0 (h : Quot p t a b 2 j L M) (hi : i+0 = 8+j) :
    L.coeff i = 1 := by
  have he := h.high i
  rw [coeff_X_pow_mul',ite_eq_left (by omega)] at he
  rw [show 2*12+i-j = 16+16 by omega] at he
  unfold fixed raw upperForm next at he
  rw [square_product,sq (cornerB _ _ _ _ _),cornerB_product] at he
  rw [h.zero (i := i+2) (by omega),
    h.zero (i := i+4) (by omega),
    h.zero (i := i+6) (by omega),
    h.zero (i := i+8) (by omega),
    h.zero (i := i+10) (by omega),
    h.zero (i := i+12) (by omega),
    h.zero (i := i+14) (by omega),
    h.zero (i := i+16) (by omega)] at he
  simp only [cornerB,coeff_add,coeff_C_mul,coeff_X_pow] at he
  norm_num at he
  linear_combination he

omit [CharZero K] in
theorem Quot.double1 (h : Quot p t a b 2 j L M) (hi : i+2 = 8+j) :
    L.coeff i = 2*p := by
  have he := h.high i
  rw [coeff_X_pow_mul',ite_eq_left (by omega)] at he
  rw [show 2*12+i-j = 16+14 by omega] at he
  unfold fixed raw upperForm next at he
  rw [square_product,sq (cornerB _ _ _ _ _),cornerB_product] at he
  rw [h.double0 (i := i+2) (by omega),
    h.zero (i := i+4) (by omega),
    h.zero (i := i+6) (by omega),
    h.zero (i := i+8) (by omega),
    h.zero (i := i+10) (by omega),
    h.zero (i := i+12) (by omega),
    h.zero (i := i+14) (by omega),
    h.zero (i := i+16) (by omega)] at he
  simp only [cornerB,coeff_add,coeff_C_mul,coeff_X_pow] at he
  norm_num at he
  linear_combination he

theorem Quot.double2 (h : Quot p t a b 2 j L M) (hi : i+4 = 8+j) :
    L.coeff i = (3*p^2+2*t)/3 := by
  have he := h.high i
  rw [coeff_X_pow_mul',ite_eq_left (by omega)] at he
  rw [show 2*12+i-j = 16+12 by omega] at he
  unfold fixed raw upperForm next at he
  rw [square_product,sq (cornerB _ _ _ _ _),cornerB_product] at he
  rw [h.double1 (i := i+2) (by omega),
    h.double0 (i := i+4) (by omega),
    h.zero (i := i+6) (by omega),
    h.zero (i := i+8) (by omega),
    h.zero (i := i+10) (by omega),
    h.zero (i := i+12) (by omega),
    h.zero (i := i+14) (by omega),
    h.zero (i := i+16) (by omega)] at he
  simp only [cornerB,coeff_add,coeff_C_mul,coeff_X_pow] at he
  norm_num at he
  linear_combination he

theorem Quot.double3 (h : Quot p t a b 2 j L M) (hi : i+6 = 8+j) :
    L.coeff i = 2*a*t/3 := by
  have he := h.high i
  rw [coeff_X_pow_mul',ite_eq_left (by omega)] at he
  rw [show 2*12+i-j = 16+10 by omega] at he
  unfold fixed raw upperForm next at he
  rw [square_product,sq (cornerB _ _ _ _ _),cornerB_product] at he
  rw [h.double2 (i := i+2) (by omega),
    h.double1 (i := i+4) (by omega),
    h.double0 (i := i+6) (by omega),
    h.zero (i := i+8) (by omega),
    h.zero (i := i+10) (by omega),
    h.zero (i := i+12) (by omega),
    h.zero (i := i+14) (by omega),
    h.zero (i := i+16) (by omega)] at he
  simp only [cornerB,coeff_add,coeff_C_mul,coeff_X_pow] at he
  norm_num at he
  linear_combination he

theorem Quot.double4 (h : Quot p t a b 2 j L M) (hi : i+8 = 8+j) :
    L.coeff i = t^2*(6*b-1)/9 := by
  have he := h.high i
  rw [coeff_X_pow_mul',ite_eq_left (by omega)] at he
  rw [show 2*12+i-j = 16+8 by omega] at he
  unfold fixed raw upperForm next at he
  rw [square_product,sq (cornerB _ _ _ _ _),cornerB_product] at he
  rw [h.double3 (i := i+2) (by omega),
    h.double2 (i := i+4) (by omega),
    h.double1 (i := i+6) (by omega),
    h.double0 (i := i+8) (by omega),
    h.zero (i := i+10) (by omega),
    h.zero (i := i+12) (by omega),
    h.zero (i := i+14) (by omega),
    h.zero (i := i+16) (by omega)] at he
  simp only [cornerB,coeff_add,coeff_C_mul,coeff_X_pow] at he
  norm_num at he
  linear_combination he

theorem Quot.double5 (h : Quot p t a b 2 j L M) (hi : i+10 = 8+j) :
    L.coeff i = -2*t^2*(a+3*b*p-p)/9 := by
  have he := h.high i
  rw [coeff_X_pow_mul',ite_eq_left (by omega)] at he
  rw [show 2*12+i-j = 16+6 by omega] at he
  unfold fixed raw upperForm next at he
  rw [square_product,sq (cornerB _ _ _ _ _),cornerB_product] at he
  rw [h.double4 (i := i+2) (by omega),
    h.double3 (i := i+4) (by omega),
    h.double2 (i := i+6) (by omega),
    h.double1 (i := i+8) (by omega),
    h.double0 (i := i+10) (by omega),
    h.zero (i := i+12) (by omega),
    h.zero (i := i+14) (by omega),
    h.zero (i := i+16) (by omega)] at he
  simp only [cornerB,coeff_add,coeff_C_mul,coeff_X_pow] at he
  norm_num at he
  linear_combination he

end J2.ThreeEightyFour.FourOrbit
