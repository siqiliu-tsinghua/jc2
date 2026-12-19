module

public import J2.ThreeEightyFour.HalfMoments
public import J2.Residue.SecondAmplitude
import J2.Good.Dilation

/-! # Two coefficients of the moving quotient in terms of total derivatives -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial GD Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {A B a b D E U V F G H f g s : K[X]} {u v w c d r z J : K} {i j k : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem Rows.first_quotient (h : Rows A B a b D E V r w c d) :
    2*(A*b-a*B) = 2*(C r+C w*X^2)*(A*derivative B-derivative A*B)-
      C w*X*A*B-2*C c*A^2 := by
  linear_combination A*h.other-2*B*h.first

set_option maxHeartbeats 700000 in
omit [IsAlgClosed K] in
theorem Rows.second_quotient (h : Rows A B a b D E V r w c d) :
    let N := A*b-a*B
    12*secondNumerator A B a b D E =
      6*(C r+C w*X^2)*(A*derivative N-2*derivative A*N)+
      6*V*A*(A*derivative B-derivative A*B)-2*derivative V*A^2*B-2*C d*A*B := by
  have he : 2*C (3*w/2) = 3*C w := by
    rw [← map_ofNat (C : K →+* K[X]) 2,← map_ofNat (C : K →+* K[X]) 3,← map_mul,
      ← map_mul]; congr 1; ring
  have ht := h.large
  simp only [derivative_add,derivative_mul,derivative_C,zero_mul,zero_add] at ht
  dsimp only [secondNumerator]
  rw [derivative_sub,derivative_mul,derivative_mul]
  linear_combination
    6*A^2*ht-2*A*B*h.small-3*A*a*h.other+(-6*C c*A^2-6*A*b+12*a*B)*h.first+
    X*a*A*B*he

open Good in
omit [IsAlgClosed K] in
theorem odd_moment (h : Terminal 2 3 23 2 57 A B f g u J) (hj : Odd j) :
    Amplitude A (X^j*B) 0 := by
  have ha : Good.dilate (-1:K) A = A := by
    ext i
    rw [coeff_dilate]
    rcases Nat.even_or_odd i with hi|hi
    · rw [hi.neg_one_pow,mul_one]
    by_cases hl : i ≤ 46
    · rw [h.first i hl (by have := Nat.odd_iff.mp hi; omega),zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [h.da]; omega),zero_mul]
  have hb : Good.dilate (-1:K) B = -B := by
    ext i
    rw [coeff_dilate,coeff_neg]
    rcases Nat.even_or_odd i with hi|hi
    · by_cases hl : i ≤ 69
      · rw [h.second i hl (by have := Nat.even_iff.mp hi; omega),zero_mul,neg_zero]
      rw [coeff_eq_zero_of_natDegree_lt (by rw [h.db]; omega),zero_mul,neg_zero]
    rw [hi.neg_one_pow,mul_neg_one]
  let T := X^j*B
  have hv : Good.dilate (-1:K) T = T := by
    unfold T
    rw [map_mul,map_pow,dilate_X,map_neg,map_one,neg_one_mul,hj.neg_pow,hb,neg_mul_neg]
  have hd := natDegree_mod_lt T (show A.natDegree ≠ 0 by rw [h.da]; decide)
  have hm : A ∣ T-(T%A) := ⟨T/A,by linear_combination -(EuclideanDomain.mod_add_div T A)⟩
  have hp := map_dvd (Good.dilate (-1:K)) hm
  rw [ha,map_sub,hv] at hp
  have hl : (Good.dilate (-1:K) (T%A)).natDegree ≤ (T%A).natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_dilate,coeff_eq_zero_of_natDegree_lt hi,zero_mul]
  have he : Good.dilate (-1:K) (T%A) = T%A := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt _ ((natDegree_sub_le ..).trans_lt
      (max_lt (hl.trans_lt hd) hd))
    simpa using dvd_sub hm hp
  refine ⟨T%A,hd,?_,hm⟩
  have hz := congrArg (fun G : K[X] => G.coeff 45) he
  rw [h.da,zero_mul]
  norm_num [coeff_dilate] at hz ⊢
  linear_combination -hz/2

end J2.ThreeEightyFour.Half
