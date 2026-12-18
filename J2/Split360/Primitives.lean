module

public import J2.Split360.Regularity

/-! # Polynomial primitives of the first and third powers -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a b J : K} {D L A R S N B F V : K[X]} {k : ℕ}

private theorem solution (hr : RegularEquation L R) (hb : B ≠ 0) (hc : b ≠ 0)
    (h : C a*(L*(derivative N*B-N*derivative B)+R*N*B)=C b*S*B^2) :
    ∃ U : K[X], L*derivative U+R*U=S := by
  refine hr.integrate hb (N:=C (a/b)*N) ?_
  apply mul_left_cancel₀ (C_ne_zero.mpr hc)
  rw [derivative_C_mul]
  have hh : C b*C (a/b)=C a := by rw [← map_mul,mul_div_cancel₀ a hc]
  calc
    _ = C b*C (a/b)*(L*(derivative N*B-N*derivative B)+R*N*B) := by ring
    _ = _ := by rw [hh,h];ring

theorem primitive₁ (hr : RegularEquation (3*A*D) (D-5*A*derivative D))
    (hn : D ≠ 0) (ha : derivative A = 1)
    (hj : J ≠ 0) (hf : F ≠ 0) (hu : F=A*D^7)
    (h : 30375*(3*F*derivative V-(3*(k:K[X])-1)*derivative F*V)=
      -46*C J*F^k*D^2*L) :
    ∃ U, 3*A*D*derivative U+(D-5*A*derivative D)*U=L := by
  apply solution hr (pow_ne_zero k hf) (a:=30375) (N:=D^4*V)
    (show -46*J ≠ 0 from mul_ne_zero (by norm_num) hj)
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  have hd : derivative F=D^7+7*A*D^6*derivative D := by
    rw [hu,derivative_mul,ha,derivative_pow,C_eq_natCast];norm_num;ring
  have ht := scaled_derivative_pow F k
  rw [hd] at h ht
  rw [derivative_mul,derivative_pow,C_eq_natCast,map_mul,map_neg,map_ofNat,map_ofNat]
  rw [hu] at *
  norm_num
  linear_combination (A*D^7)^k*h - 91125*V*ht

theorem primitive₃ (hr : RegularEquation (A*D) (-(2*A*derivative D)))
    (hj : J ≠ 0) (hf : F ≠ 0)
    (h : 2278125*A*D^3*(F*derivative V-((k:K[X])-1)*derivative F*V)=
      -16*C J*F^k*L) :
    ∃ U, A*D*derivative U+(-(2*A*derivative D))*U=L := by
  apply solution hr (pow_ne_zero k hf) (a:=2278125) (N:=D^2*F*V)
    (show -16*J ≠ 0 from mul_ne_zero (by norm_num) hj)
  rw [derivative_mul,derivative_mul,derivative_pow,C_eq_natCast,map_mul,map_neg,map_ofNat,map_ofNat]
  norm_num
  linear_combination F^k*h - 2278125*A*D^3*V*scaled_derivative_pow F k

end J2.Split360
