module

public import J2.GD.Integer
public import J2.Lower.Stop
public import J2.Crossing.Row

/-! # Negative clock on a face of a Keller pair -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
namespace GD

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight} {A B : ℤ}

theorem col_ne (hp : IsWeightedHomogeneous w P A) (hw : w 0 ≠ 0) (hn : P ≠ 0) :
    col P ≠ 0 :=
  profile_ne hp (by decide : (1:Fin 2) ≠ 0) hw hn

theorem col_congruence (hp : IsWeightedHomogeneous w P A) (hw : w 0 ≠ 0) (hn : P ≠ 0) :
    w 0 ∣ A-w 1*(col P).rootMultiplicity 0 := by
  obtain ⟨m,hm,he⟩ := (profile_bottom hp (by decide : (1:Fin 2) ≠ 0) hw hn).realized
  rw [wt_neg,wt_axis,neg_inj] at he
  change (m 1:ℤ) = (col P).natTrailingDegree at he
  refine ⟨m 0,?_⟩
  rw [row_order_zero,← he,← wt_eq_of_mem hp hm,wt_pair]; ring

theorem col_cross (hp : IsWeightedHomogeneous w P A) (hq : IsWeightedHomogeneous w Q B) :
    (A:Polynomial K)*col P*Polynomial.derivative (col Q) -
      (B:Polynomial K)*col Q*Polynomial.derivative (col P) =
      Polynomial.C (w 0:K)*col (jac P Q) := by
  have h := congrArg col (euler_cross hp hq 1)
  simp only [flux,show (1:Fin 2) ≠ 0 by decide,ite_false,map_sub,map_mul,map_intCast,
    col_deriv,col_x,mul_one] at h
  rw [map_intCast]
  exact h

end GD
open GD

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K} {w : Weight} {A : ℤ}

/-- The entire descent uses polynomial auxiliary pairs over the coefficient field. -/
theorem Keller.negative (h : Keller P Q) (hp : Top w P A) (ha : 0 < A)
    (hw : 0 < w 0) (he : w 0+w 1 < 0) :
    ∃ N D : Polynomial K,
      Negative (-(w 0+w 1)).toNat A.toNat (col (face w A P)) N D (w 0:K) ∧
      Character (w 0) (-(w 1)) N D := by
  obtain ⟨c,hc,hJ⟩ := h
  have hn : Q ≠ 0 := nonzero_of_jac_ne (ne_of_eq_of_ne hJ (C_ne_zero.mpr hc))
  obtain ⟨t,ht⟩ := top_exists w hn
  have hr : Top w (C (1:K)) 0 := top_C w one_ne_zero
  obtain ⟨U,S,u,d,hd,hu,hs,hU,hS,huJ,hsJ⟩ :=
    stop_factor hp ha hr ht (top_C w hc)
      (by rw [hJ,map_one,mul_one]) (by
        rw [(isWeightedHomogeneous_C w c).weightedHomogeneousComponent_same,jac_C_right])
  rw [(isWeightedHomogeneous_C w (1:K)).weightedHomogeneousComponent_same,map_one,
    mul_one] at huJ
  have hh := homogeneous_face w A P
  have hf := GD.col_ne hh hw.ne' hp.ne
  have hg := GD.col_ne hu hw.ne' hU
  have hj := GD.col_ne hs hw.ne' hS
  have hs' := col_cross hh hs
  rw [hsJ,map_zero,mul_zero,sub_eq_zero,show d = A+u-(w 0+w 1) by omega] at hs'
  have hu' := col_cross hh hu
  rw [huJ] at hu'
  refine ⟨_,_,Negative.of_stop hf hj ha he (Int.cast_ne_zero.mpr hw.ne') hs' hu',?_⟩
  unfold Character
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hf hg),Nat.cast_add]
  have hl := dvd_sub (dvd_sub (dvd_add (col_congruence hh hw.ne' hp.ne)
    (col_congruence hu hw.ne' hU)) (col_congruence hs hw.ne' hS)) (dvd_refl (w 0))
  convert hl using 1
  linear_combination -hd

end J2
