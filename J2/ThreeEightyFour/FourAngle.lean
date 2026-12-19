module

public import J2.ThreeEightyFour.FourResponse

/-! # The nine scalar equations of the monic 12/16 corner -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H U V R : Plane K} {z w a b c d J : K} {f : K[X]} {i j n p : ℕ}
    {A B L R₁ : K[X]} {t q s h l v u e k m r δ : K}

def cornerA (a b c d : K) := X^12 + C a*X^10 + C b*X^8 + C c*X^6 + C d*X^4
def cornerB (e f g h l : K) := X^16 + C e*X^14 + C f*X^12 + C g*X^10 + C h*X^8 + C l*X^6

theorem Table.left_shape (hp : Table P 3) :
    border P = cornerA ((border P).coeff 10) ((border P).coeff 8) ((border P).coeff 6) ((border P).coeff 4) := by
  ext j
  simp only [cornerA,coeff_add,coeff_C_mul,coeff_X_pow]
  by_cases hj : j ≤ 12
  · have ht : (border P).coeff 12 = 1 := hp.monic.border_top
    have hz (l : ℕ) (hw : 3*l < 12 ∨ ¬ 2 ∣ l) : (border P).coeff l = 0 := by
      rw [← coeffX_zero,coeffX_coeff]
      by_contra h
      have := hp.parity _ _ h
      exact h (hp.low _ _ (by omega))
    interval_cases j <;> norm_num [ht] <;> exact hz _ (by decide)
  have ht : (border P).natDegree = 12 := hp.monic.border_degree
  simp [coeff_eq_zero_of_natDegree_lt (show (border P).natDegree < j by omega),
    show j ≠ 12 by omega,show j ≠ 10 by omega,show j ≠ 8 by omega,show j ≠ 6 by omega,show j ≠ 4 by omega]

theorem Table.right_shape (hp : Table P 4) :
    border P = cornerB ((border P).coeff 14) ((border P).coeff 12) ((border P).coeff 10) ((border P).coeff 8) ((border P).coeff 6) := by
  ext j
  simp only [cornerB,coeff_add,coeff_C_mul,coeff_X_pow]
  by_cases hj : j ≤ 16
  · have ht : (border P).coeff 16 = 1 := hp.monic.border_top
    have hz (l : ℕ) (hw : 3*l < 16 ∨ ¬ 2 ∣ l) : (border P).coeff l = 0 := by
      rw [← coeffX_zero,coeffX_coeff]
      by_contra h
      have := hp.parity _ _ h
      exact h (hp.low _ _ (by omega))
    interval_cases j <;> norm_num [ht] <;> exact hz _ (by decide)
  have ht : (border P).natDegree = 16 := hp.monic.border_degree
  simp [coeff_eq_zero_of_natDegree_lt (show (border P).natDegree < j by omega),
    show j ≠ 16 by omega,show j ≠ 14 by omega,show j ≠ 12 by omega,show j ≠ 10 by omega,show j ≠ 8 by omega,show j ≠ 6 by omega]

structure Angle (a b c d e f g h l J : K) : Prop where
  h1 : -24*e + 32*a = 0
  h2 : -48*f + 8*a*e + 64*b = 0
  h3 : -72*g - 16*a*f + 40*b*e + 96*c = 0
  h4 : -96*h - 40*a*g + 16*b*f + 72*c*e + 128*d = 0
  h5 : -120*l - 64*a*h - 8*b*g + 48*c*f + 104*d*e = 0
  h6 : -88*a*l - 32*b*h + 24*c*g + 80*d*f = 0
  h7 : -56*b*l + 56*d*g = 0
  h8 : -24*c*l + 32*d*h = 0
  h9 : 8*d*l = J

variable {f g : K}

theorem left_coeff (A : K[X]) (i : ℕ) (a b c d : K) :
    (cornerA a b c d*derivative A).coeff i =
      (if 12 ≤ i then (A.coeff (i-12+1)*↑(i-12+1:ℕ)) else 0) +
      (if 10 ≤ i then a*(A.coeff (i-10+1)*↑(i-10+1:ℕ)) else 0) +
      (if 8 ≤ i then b*(A.coeff (i-8+1)*↑(i-8+1:ℕ)) else 0) +
      (if 6 ≤ i then c*(A.coeff (i-6+1)*↑(i-6+1:ℕ)) else 0) +
      (if 4 ≤ i then d*(A.coeff (i-4+1)*↑(i-4+1:ℕ)) else 0) := by
  simp only [cornerA,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',coeff_derivative,
    mul_ite,mul_zero,Nat.cast_add,Nat.cast_one]

theorem right_coeff (A : K[X]) (i : ℕ) (e f g h l : K) :
    (cornerB e f g h l*derivative A).coeff i =
      (if 16 ≤ i then (A.coeff (i-16+1)*↑(i-16+1:ℕ)) else 0) +
      (if 14 ≤ i then e*(A.coeff (i-14+1)*↑(i-14+1:ℕ)) else 0) +
      (if 12 ≤ i then f*(A.coeff (i-12+1)*↑(i-12+1:ℕ)) else 0) +
      (if 10 ≤ i then g*(A.coeff (i-10+1)*↑(i-10+1:ℕ)) else 0) +
      (if 8 ≤ i then h*(A.coeff (i-8+1)*↑(i-8+1:ℕ)) else 0) +
      (if 6 ≤ i then l*(A.coeff (i-6+1)*↑(i-6+1:ℕ)) else 0) := by
  simp only [cornerB,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',coeff_derivative,
    mul_ite,mul_zero,Nat.cast_add,Nat.cast_one]

theorem read_angle (he : 12*cornerA a b c d*derivative (cornerB e f g h l)-
    16*cornerB e f g h l*derivative (cornerA a b c d) = C J*X^9) :
    Angle a b c d e f g h l J := by
  have hx (i : ℕ) := congrArg (fun T : K[X] => T.coeff i) he
  rw [mul_assoc,mul_assoc (16:K[X]),← map_ofNat (C : K →+* K[X]) 12,
    ← map_ofNat (C : K →+* K[X]) 16] at hx
  simp only [coeff_sub,coeff_C_mul,coeff_X_pow,left_coeff,right_coeff] at hx
  constructor
  · have hv := hx 25
    norm_num [cornerA,cornerB,coeff_X_pow,coeff_C_mul] at hv
    linear_combination hv
  · have hv := hx 23
    norm_num [cornerA,cornerB,coeff_X_pow,coeff_C_mul] at hv
    linear_combination hv
  · have hv := hx 21
    norm_num [cornerA,cornerB,coeff_X_pow,coeff_C_mul] at hv
    linear_combination hv
  · have hv := hx 19
    norm_num [cornerA,cornerB,coeff_X_pow,coeff_C_mul] at hv
    linear_combination hv
  · have hv := hx 17
    norm_num [cornerA,cornerB,coeff_X_pow,coeff_C_mul] at hv
    linear_combination hv
  · have hv := hx 15
    norm_num [cornerA,cornerB,coeff_X_pow,coeff_C_mul] at hv
    linear_combination hv
  · have hv := hx 13
    norm_num [cornerA,cornerB,coeff_X_pow,coeff_C_mul] at hv
    linear_combination hv
  · have hv := hx 11
    norm_num [cornerA,cornerB,coeff_X_pow,coeff_C_mul] at hv
    linear_combination hv
  · have hv := hx 9
    norm_num [cornerA,cornerB,coeff_X_pow,coeff_C_mul] at hv
    linear_combination hv

end J2.ThreeEightyFour.FourOrbit
