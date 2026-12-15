module

public import J2.Fourteen.Cases

/-! # Reading the coefficient of order twenty-five in each reduced product -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial

variable {K E R : Type*} [Field K] [Field E] [CommRing R]
    {f g l : K[X]} {a b c d t u v J : K} {i j n : ℕ}

theorem coeff_sparse (t : K) : (sparse 1 t^4).coeff 25 = 4*t+12*t^2 := by
  have he : (sparse 1 t)^4 = 1+C 4*X^5 + C (6+4*t)*X^10 + C (4+12*t)*X^15 +
      C (1+12*t+6*t^2)*X^20 + C (4*t+12*t^2)*X^25 +
      C (6*t^2+4*t^3)*X^30 + C (4*t^3)*X^35 + C (t^4)*X^40 := by
    simp only [sparse,map_pow,map_ofNat,map_mul,map_add,map_one]
    ring
  rw [he]
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_one]
  norm_num

theorem expand25 (t : K) (n j : ℕ) (hj : j < 5) :
    ((1+X)^j*(1+X^5)^n*bar t^4).coeff 25 =
      (↑(n.choose 5):K)+4*t*↑(n.choose 4)+6*t^2*↑(n.choose 3)+4*t^3*↑(n.choose 2)+t^4*n := by
  let A := (1+X)^n*(1+C t*X)^4
  have he : (1+X^5)^n*bar t^4 = expand K 5 A := by simp [A,bar]
  rw [mul_assoc,he,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j' => ((1+X)^j).coeff i * (expand K 5 A).coeff j'),
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by decide))]
  · rw [coeff_one_add_X_pow,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,
      coeff_expand_mul (by decide : 0 < 5) A 5]
    have hg : (1+C t*X)^4 = 1+C (4*t)*X+C (6*t^2)*X^2+C (4*t^3)*X^3+C (t^4)*X^4 := by
      simp only [map_pow,map_ofNat,map_mul]; ring
    dsimp [A]
    rw [hg,mul_comm]
    simp only [add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,coeff_X_pow_mul',
      coeff_one_add_X_pow]
    norm_num
  intro i _ hi
  by_cases h : j < i
  · rw [coeff_one_add_X_pow,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul]
  rw [coeff_expand (by decide : 0 < 5),ite_eq_right (by omega),mul_zero]

variable [CharP K 5]

theorem two_next (t : K) :
    (((1+X)^4*bar t)^4*bar 1^20).coeff 25 = 4+t^2+2*t^3+3*t^4 := by
  have he : ((1+X)^4*bar t)^4*bar 1^20 =
      (1+X)^1*(1+X^5)^23*bar t^4 := by
    have hh : (1+(X:K[X]))^5 = 1+X^5 := by rw [add_pow_char _ _ 5,one_pow]
    rw [show bar (1:K) = 1+X^5 by simp [bar],← hh]
    generalize (1+(X:K[X])) = U
    ring
  rw [he,expand25 _ _ _ (by decide)]
  norm_num [Nat.choose]
  linear_combination (6729+7084*t+2125*t^2+202*t^3+4*t^4)*five K

theorem three_next (t : K) :
    (((1+X)^3*bar t)^4*(bar 1^2)^20).coeff 25 = 3+4*t^3+2*t^4 := by
  have he : ((1+X)^3*bar t)^4*(bar 1^2)^20 =
      (1+X)^2*(1+X^5)^42*bar t^4 := by
    have hh : (1+(X:K[X]))^5 = 1+X^5 := by rw [add_pow_char _ _ 5,one_pow]
    rw [show bar (1:K) = 1+X^5 by simp [bar],← hh]
    generalize (1+(X:K[X])) = U
    ring
  rw [he,expand25 _ _ _ (by decide)]
  norm_num [Nat.choose]
  linear_combination (170133+89544*t+13776*t^2+688*t^3+8*t^4)*five K

end J2.Fourteen
