module

public import J2.ThreeEightyFour.FourParameters
public import J2.ThreeEightyFour.FourDivision

/-! # Reading the even coefficients of the two unweighted quotients -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H U V R : Plane K} {z w a b c d J : K} {f : K[X]} {i j n : ℕ}
    {p t q h l v u e g k m r δ : K}

theorem cornerA_product (a b c d : K) (L : K[X]) (i : ℕ) :
    (cornerA a b c d * L).coeff (12+i) =
      L.coeff i + a*L.coeff (i+2) + b*L.coeff (i+4) + c*L.coeff (i+6) + d*L.coeff (i+8) := by
  simp only [cornerA,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul']
  simp [show ∀ j, j ≤ 12 → j ≤ 12+i from fun j hj => by omega,
    show 12+i-12 = i+0 by omega,
    show 12+i-10 = i+2 by omega,
    show 12+i-8 = i+4 by omega,
    show 12+i-6 = i+6 by omega,
    show 12+i-4 = i+8 by omega]
theorem cornerB_product (e f g h l : K) (L : K[X]) (i : ℕ) :
    (cornerB e f g h l * L).coeff (16+i) =
      L.coeff i + e*L.coeff (i+2) + f*L.coeff (i+4) + g*L.coeff (i+6) + h*L.coeff (i+8) + l*L.coeff (i+10) := by
  simp only [cornerB,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul']
  simp [show ∀ j, j ≤ 16 → j ≤ 16+i from fun j hj => by omega,
    show 16+i-16 = i+0 by omega,
    show 16+i-14 = i+2 by omega,
    show 16+i-12 = i+4 by omega,
    show 16+i-10 = i+6 by omega,
    show 16+i-8 = i+8 by omega,
    show 16+i-6 = i+10 by omega]

theorem leadingA (p t a b : K) : (fixed p t a b).natDegree = 12 := by
  unfold fixed raw cornerA
  compute_degree!

theorem leadingB (p t a b : K) : (upperForm p t a b).natDegree = 16 := by
  unfold upperForm next cornerB
  compute_degree!

structure Quot (p t a b : K) (s j : ℕ) (L R : K[X]) : Prop where
  eq : X^j*upperForm p t a b^s = fixed p t a b^s*L+R
  deg : R.natDegree < s*12

variable {L M : K[X]} {s : ℕ}

theorem Quot.high (h : Quot p t a b s j L M) (i : ℕ) :
    (fixed p t a b^s*L).coeff (s*12+i) = (X^j*upperForm p t a b^s).coeff (s*12+i) := by
  rw [h.eq,coeff_add,coeff_eq_zero_of_natDegree_lt (show M.natDegree < s*12+i by
    have := h.deg; omega),add_zero]

theorem Quot.zero (h : Quot p t a b s j L M) {i : ℕ} (hi : 4*s+j < i) : L.coeff i = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  by_cases hl : L = 0
  · simp [hl]; omega
  have hn : fixed p t a b ≠ 0 := fun hz => by have := leadingA p t a b; simp [hz] at this
  have hd : (fixed p t a b^s*L).natDegree ≤ 16*s+j := by
    rw [eq_sub_of_add_eq h.eq.symm]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      rw [natDegree_X_pow,natDegree_pow,leadingB]
      omega
    have := h.deg
    omega
  rw [natDegree_mul (pow_ne_zero _ hn) hl,natDegree_pow,leadingA] at hd
  omega

theorem square_product (a b c d : K) (L : K[X]) (i : ℕ) :
    (cornerA a b c d ^ 2 * L).coeff (2*12+i) =
      L.coeff i +
      (2*a)*L.coeff (i+2) +
      (2*b+a^2)*L.coeff (i+4) +
      (2*c+2*a*b)*L.coeff (i+6) +
      (2*d+2*a*c+b^2)*L.coeff (i+8) +
      (2*a*d+2*b*c)*L.coeff (i+10) +
      (2*b*d+c^2)*L.coeff (i+12) +
      (2*c*d)*L.coeff (i+14) +
      (d^2)*L.coeff (i+16) := by
  rw [sq,mul_assoc,show 2*12+i = 12+(12+i) by omega,cornerA_product]
  simp only [add_assoc (12:ℕ),cornerA_product,add_assoc i]
  norm_num
  ring

variable [CharZero K]

omit [CharZero K] in
theorem Quot.single0 (h : Quot p t a b 1 j L M) (hi : i+0 = 4+j) :
    L.coeff i = 1 := by
  have he := h.high i
  rw [pow_one,pow_one,show 1*12+i = 12+i by omega,coeff_X_pow_mul',ite_eq_left (by omega)] at he
  rw [show 12+i-j = 16 by omega] at he
  unfold fixed raw upperForm next at he
  rw [cornerA_product] at he
  rw [h.zero (i := i+2) (by omega),
    h.zero (i := i+4) (by omega),
    h.zero (i := i+6) (by omega),
    h.zero (i := i+8) (by omega)] at he
  simp only [cornerB,coeff_add,coeff_C_mul,coeff_X_pow] at he
  norm_num at he
  linear_combination he

omit [CharZero K] in
theorem Quot.single1 (h : Quot p t a b 1 j L M) (hi : i+2 = 4+j) :
    L.coeff i = p := by
  have he := h.high i
  rw [pow_one,pow_one,show 1*12+i = 12+i by omega,coeff_X_pow_mul',ite_eq_left (by omega)] at he
  rw [show 12+i-j = 14 by omega] at he
  unfold fixed raw upperForm next at he
  rw [cornerA_product] at he
  rw [h.single0 (i := i+2) (by omega),
    h.zero (i := i+4) (by omega),
    h.zero (i := i+6) (by omega),
    h.zero (i := i+8) (by omega)] at he
  simp only [cornerB,coeff_add,coeff_C_mul,coeff_X_pow] at he
  norm_num at he
  linear_combination he

theorem Quot.single2 (h : Quot p t a b 1 j L M) (hi : i+4 = 4+j) :
    L.coeff i = t/3 := by
  have he := h.high i
  rw [pow_one,pow_one,show 1*12+i = 12+i by omega,coeff_X_pow_mul',ite_eq_left (by omega)] at he
  rw [show 12+i-j = 12 by omega] at he
  unfold fixed raw upperForm next at he
  rw [cornerA_product] at he
  rw [h.single1 (i := i+2) (by omega),
    h.single0 (i := i+4) (by omega),
    h.zero (i := i+6) (by omega),
    h.zero (i := i+8) (by omega)] at he
  simp only [cornerB,coeff_add,coeff_C_mul,coeff_X_pow] at he
  norm_num at he
  linear_combination he

theorem Quot.single3 (h : Quot p t a b 1 j L M) (hi : i+6 = 4+j) :
    L.coeff i = t*(a-p)/3 := by
  have he := h.high i
  rw [pow_one,pow_one,show 1*12+i = 12+i by omega,coeff_X_pow_mul',ite_eq_left (by omega)] at he
  rw [show 12+i-j = 10 by omega] at he
  unfold fixed raw upperForm next at he
  rw [cornerA_product] at he
  rw [h.single2 (i := i+2) (by omega),
    h.single1 (i := i+4) (by omega),
    h.single0 (i := i+6) (by omega),
    h.zero (i := i+8) (by omega)] at he
  simp only [cornerB,coeff_add,coeff_C_mul,coeff_X_pow] at he
  norm_num at he
  linear_combination he

end J2.ThreeEightyFour.FourOrbit
