module

public import J2.ThreeNinetyOne.Eleven.SecondSlots

/-! # Three consecutive coefficients of the normalized forcing -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}


theorem drift_slots (n : ℕ) (u v : K) (h : K[X]) :
    drift 6 n u v h =
      C u*(C 8*GD.radial h+C (5*(n:K)-48)*h)+
        X*(C v*(C 8*GD.radial h+C (4*(n:K)-48)*h)) := by
  simp only [drift,map_mul,map_ofNat,map_sub,map_natCast,Nat.cast_ofNat]
  ring

theorem drift_zero (n : ℕ) (u v : K) (h : K[X]) :
    (drift 6 n u v h).coeff 0 = (5*(n:K)-48)*u*h.coeff 0 := by
  rw [drift_slots]
  simp only [coeff_add,coeff_C_zero,GD.radial_coeff,Nat.cast_zero,zero_mul,
    mul_coeff_zero,coeff_X_zero]
  ring

theorem drift_next (n : ℕ) (u v : K) (h : K[X]) (i : ℕ) :
    (drift 6 n u v h).coeff (i+1) =
      (8*((i:K)+1)+5*n-48)*u*h.coeff (i+1)+(8*i+4*n-48)*v*h.coeff i := by
  rw [drift_slots,coeff_add,coeff_X_mul]
  simp only [coeff_C_mul,coeff_add,GD.radial_coeff,Nat.cast_add,Nat.cast_one]
  ring

theorem second_origin (h₀ : h.coeff 0 = 1) (u v z : K) :
    (secondDrive h u v z).coeff 0 = 2064*u^2 ∧
    (secondDrive h u v z).coeff 1 = 1400*h.coeff 1*u^2+3824*u*v := by
  have ht (i : ℕ) (hi : i < 2) : (X^2*(GD.radial h-5*h)).coeff i = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi
  simp only [secondDrive,drive₂,coeff_sub,coeff_C_mul,drift_zero,
    ht 0 (by decide),ht 1 (by decide)]
  rw [drift_next,drift_next,drift_zero,h₀]
  norm_num
  constructor <;> ring

theorem second_next (u v z : K) (h : K[X]) (i : ℕ) :
    (secondDrive h u v z).coeff (i+2) =
      (8*((i:K)+2)-48)*(8*(i+2)-43)*u^2*h.coeff (i+2)+
      ((8*(i+2)-48)*(8*(i+1)-44)+(8*(i+1)-48)*(8*(i+1)-43))*u*v*h.coeff (i+1)+
      ((8*(i+1)-48)*(8*i-44)*v^2-2*(i-5)*z)*h.coeff i := by
  rw [secondDrive,drive₂,coeff_sub,drift_next,drift_next,drift_next,
    coeff_C_mul,coeff_X_pow_mul,coeff_sub,GD.radial_coeff,← map_ofNat C 5,coeff_C_mul]
  push_cast
  ring

end J2.ThreeNinetyOne.Eleven
