module

public import J2.TwoTwenty.Split

/-! # The three adjacent columns of the centered correction -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

section
variable {R : Type*} [CommRing R]

def headTerm (n i : R) := 25*n*(5-i)*(1-n*i)
def midTerm (n v i : R) := 25*((5-i)*(1-n*i)+n*(4-i)*(v-i))
def endTerm (v i : R) := 25*(4-i)*(v-i)
def gapTerm (i : R) := 50*(4-i)
def resonance (k h : ℕ → R) (j : ℕ) :=
  ∑ i ∈ Finset.range (j+1), (5*((j:R)-i)-(23+i))*k (j-i)*h (23+i)
end

variable {K : Type*} [Field K] [CharZero K] {a c : K} {k b T Z : Polynomial K}

local notation "D" => GD.radial
local notation "N" => (3/13:K)
local notation "V" => (9/2:K)

omit [CharZero K] in
theorem transport_zero (a : K) (k : Polynomial K) :
    (transportRoot k (horizontal a) (verticalPart a)).coeff 0 = k.coeff 0 := by
  simp [transportRoot,coeff_zero_eq_eval_zero,horizontal,verticalPart,GD.radial]

theorem transport_succ (a : K) (k : Polynomial K) (i : ℕ) :
    (transportRoot k (horizontal a) (verticalPart a)).coeff (i+1) =
      (1-N*(i+1))*k.coeff (i+1)+a*(V-i)*k.coeff i := by
  simp only [transportRoot,horizontal,verticalPart,add_mul,mul_assoc,one_mul,coeff_sub,
    coeff_add,coeff_C_mul,coeff_X_mul,GD.radial_coeff,Nat.cast_succ]
  ring

theorem correction_zero (k : Polynomial K) (a c : K) :
    (correction c k (horizontal a) (verticalPart a)).coeff 0 =
      headTerm N 0*k.coeff 0 := by
  simp only [correction,horizontal,mul_assoc,add_mul,coeff_sub,coeff_ofNat_mul,
    coeff_add,coeff_C_mul,GD.radial_coeff,Nat.cast_zero,zero_mul,sub_zero]
  simp [transportRoot,coeff_zero_eq_eval_zero,verticalPart,GD.radial,headTerm]
  ring

omit [CharZero K] in
theorem horizontal_succ (a : K) (f : Polynomial K) (i : ℕ) :
    (horizontal a*f).coeff (i+1) = N*f.coeff (i+1)+a*f.coeff i := by
  rw [horizontal,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_C_mul,coeff_X_mul]

theorem correction_one (k : Polynomial K) (a c : K) :
    (correction c k (horizontal a) (verticalPart a)).coeff 1 =
      headTerm N 1*k.coeff 1+a*midTerm N V 0*k.coeff 0 := by
  have hz : (X^2*k).coeff 1 = 0 := X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by decide)
  rw [correction,mul_assoc,mul_assoc 30,mul_assoc (C c),coeff_sub,coeff_ofNat_mul,
    coeff_ofNat_mul,coeff_C_mul,hz,horizontal_succ a _ 0]
  simp only [coeff_sub,coeff_ofNat_mul,GD.radial_coeff,transport_succ,transport_zero,
    Nat.cast_zero,headTerm,midTerm]
  ring

theorem correction_more (k : Polynomial K) (a c : K) (i : ℕ) :
    (correction c k (horizontal a) (verticalPart a)).coeff (i+2) =
      headTerm N (i+2)*k.coeff (i+2)+a*midTerm N V (i+1)*k.coeff (i+1)+
        (a^2*endTerm V i-30*c)*k.coeff i := by
  have hx : (X^2*k).coeff (i+2) = k.coeff i := by rw [coeff_X_pow_mul]
  rw [correction,mul_assoc,mul_assoc 30,mul_assoc (C c),coeff_sub,coeff_ofNat_mul,
    coeff_ofNat_mul,coeff_C_mul,hx,horizontal_succ a _ (i+1)]
  simp only [coeff_sub,coeff_ofNat_mul,GD.radial_coeff,transport_succ,headTerm,midTerm,
    endTerm,Nat.cast_add,Nat.cast_one]
  ring

end J2.TwoTwenty
