module

public import J2.ThreeNinetyOne.Eleven.CubicCorrection

/-! # Binomial convolution formulas for the second correction -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


def offset (n j i : ℕ) := if j ≤ i then binom n (i-j) else 0

def firstCoeff (n i : ℕ) :=
  4*offset (n+1) 2 i+3*offset n 3 i+2*offset (n+3) 7 i+
    offset (n+3) 14 i+offset (n+3) 21 i

def firstPoly (K : Type*) [Field K] := part (4:K) 3+correction K

theorem offset_coeff (n j i : ℕ) :
    (L (1:K)^n*X^j).coeff i = (offset n j i:K) := by
  rw [coeff_mul_X_pow',offset,lin_coeff,one_pow,mul_one,binom_eq]
  split <;> simp

theorem first_coeff (n i : ℕ) :
    (L (1:K)^n*firstPoly K).coeff i = (firstCoeff n i:K) := by
  have he : L (1:K)^n*firstPoly K = C 4*(L 1^(n+1)*X^2)+C 3*(L 1^n*X^3)+
      C 2*(L 1^(n+3)*X^7)+L 1^(n+3)*X^14+L 1^(n+3)*X^21 := by
    simp only [firstPoly,part_form,correction,pow_add,map_ofNat]
    ring
  rw [he]
  simp only [coeff_add,coeff_C_mul,offset_coeff,firstCoeff,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat]

def secondCoeff (i : ℕ) : ℕ :=
  [0,0,0,0,1,4,1,0,6,1,2,3,5,3,2,5,3,4,3,5,3,1,5,0,4,1,4,1][i]?.getD 0

def secondPoly (K : Type*) [Field K] : K[X] :=
  ∑ i ∈ Finset.range 28, C (secondCoeff i:K)*X^i

theorem second_degree : (secondPoly K).natDegree ≤ 27 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have := Finset.mem_range.mp hi
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow i).le.trans (by omega))

theorem second_coeff (i : ℕ) : (secondPoly K).coeff i = (secondCoeff i:K) := by
  rw [secondPoly,finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_C_mul,coeff_X_pow_self,mul_one]
  · intro j _ hj
    rw [coeff_C_mul,coeff_X_pow,ite_eq_right (Ne.symm hj),mul_zero]
  intro hi
  rw [Finset.mem_range] at hi
  rw [coeff_C_mul,secondCoeff,List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)]
  simp

theorem second_low : X^4 ∣ secondPoly K := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [second_coeff,show secondCoeff i = 0 by interval_cases i <;> decide,Nat.cast_zero]

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total f i+f i

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [total]
  | succ i ih => rw [total,ih,Finset.sum_range_succ]

def nextCoeff (n i : ℕ) := total (fun j => secondCoeff j*binom n (i-j)) (i+1)
def squareCoeff (n i : ℕ) := total (fun j => firstCoeff 0 j*firstCoeff n (i-j)) (i+1)

theorem next_coeff (n i : ℕ) :
    (L (1:K)^n*secondPoly K).coeff i = (nextCoeff n i:K) := by
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j => (secondPoly K).coeff k*(L 1^n).coeff j),nextCoeff,total_eq]
  simp only [second_coeff,lin_coeff,one_pow,mul_one,binom_eq,Nat.cast_sum,Nat.cast_mul]

theorem square_coeff (n i : ℕ) :
    (L (1:K)^n*firstPoly K^2).coeff i = (squareCoeff n i:K) := by
  have hf (j : ℕ) : (firstPoly K).coeff j = (firstCoeff 0 j:K) := by
    simpa only [pow_zero,one_mul] using first_coeff (K:=K) 0 j
  rw [show L (1:K)^n*firstPoly K^2 = firstPoly K*(L 1^n*firstPoly K) by ring,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k j => (firstPoly K).coeff k*(L (1:K)^n*firstPoly K).coeff j),squareCoeff,total_eq]
  simp only [hf,first_coeff,Nat.cast_sum,Nat.cast_mul]

def value (n i : ℕ) := binom (3*n) i + 7*n*firstCoeff (3*(n-1)) i +
  49*(n*nextCoeff (3*(n-1)) i+binom n 2*squareCoeff (3*(n-2)) i)

def leftCoeff (n i : ℕ) := n*offset (3*(n-1)+1) 2 i
def rightCoeff (n i : ℕ) := n*offset (3*(n-1)) 3 i

end DoublePlus

end J2.ThreeNinetyOne.Eleven
