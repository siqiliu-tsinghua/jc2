module

public import J2.Trace.Moment
public import J2.Residue.Piece

/-! # Resonance for a single factor to finite precision

The cofactor of a monic piece occurs once in the numerator and once
in the Jacobian. This lets the trace argument work without first
dividing the entire polynomial by its highest coefficient.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Residue

variable {K : Type*} [Field K] {P Q B R : Plane K} {m N i n : ℕ} {J : K} {E F : ℤ}

theorem Piece.jac_mod (h : Piece P Q B R m N) (E F : ℤ) :
    ∃ U V, Q*localJac E F B Q - R*localJac E F P Q = B*U + x K^N*V := by
  obtain ⟨A,H,Z,T,_,hp,hq⟩ := h.data
  have hr : localJac E F P Q = localJac E F B Q*A + B*localJac 0 F A Q +
      x K^N*localJac (E-N) F Z Q := by
    rw [hp]
    have ha := radial_mul E 0 B A
    have hb := radial_mul N (E-N) (x K^N) Z
    rw [add_zero] at ha
    rw [add_sub_cancel,show radial N (x K^N) = 0 by
      rw [radial,Int.cast_natCast,scaled_diff_pow,pderiv_X_self,mul_one,sub_self],
      zero_mul,zero_add] at hb
    have hc : radial E (B*A+x K^N*Z) = radial E (B*A)+radial E (x K^N*Z) := by
      simp only [radial,map_add]; ring
    simp only [localJac,hc,ha,hb,map_add,pderiv_mul,pderiv_pow,x,
      pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
    ring
  refine ⟨H*localJac E F B Q-R*localJac 0 F A Q,
    T*localJac E F B Q-R*localJac (E-N) F Z Q,?_⟩
  linear_combination localJac E F B Q*hq - R*hr

theorem Piece.resonance [CharZero K] (h : Piece P Q B R m N) (hm : 0 < m)
    (hj : localJac E F P Q = C J*x K^n) (hn : J ≠ 0)
    (he : (2:ℤ)*F = (i:ℤ)+n) (hi : i+n < N) : entry R i (m-1) = 0 := by
  let d : Trace.Base K := ⟨B,m,hm,h.monic⟩
  obtain ⟨U,V,hu⟩ := h.jac_mod E F
  have ha := congrArg d.res hu
  rw [hj,d.res_sub,d.res_add,d.res_zero (dvd_mul_right _ _),zero_add,
    mul_comm R,show C J*x K^n = along (Polynomial.C J*Polynomial.X^n) by
      rw [map_mul,along_C,map_pow,along_X],d.res_along,
    d.res_low h.low,← along_X,← map_pow,d.res_along] at ha
  have ht := congrArg (fun f : Polynomial K => f.coeff (i+n)) (d.local_moment E F Q 2)
  rw [coeff_eulerOp,one_mul,Nat.cast_add,show (↑(2:ℕ):ℤ) = 2 by decide,he,sub_self,
    Int.cast_zero,zero_mul,show 2-1 = (1:ℕ) from rfl,pow_one] at ht
  have hx := congrArg (fun f : Polynomial K => f.coeff (i+n)) ha
  rw [Polynomial.coeff_sub,mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_X_pow_mul',ite_eq_right (by omega)] at hx
  rw [Polynomial.coeff_neg,← Polynomial.C_eq_natCast,Polynomial.coeff_C_mul,
    eq_neg_iff_add_eq_zero,zero_add] at ht
  rw [(mul_eq_zero.mp ht).resolve_left (by norm_num),zero_sub,neg_eq_zero] at hx
  rw [← slice_coeff]
  exact (mul_eq_zero.mp hx).resolve_left hn

end J2.Residue
