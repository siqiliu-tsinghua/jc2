module

public import J2.SevenOrbit.Period

/-! # The original cusp relation and its three corrections have small brackets -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue Pivot

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g : Polynomial K}
  {J z α β : K} {A : ℤ} {k : ℕ}

structure Ready (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends Rows P f where
  right : Layer 0 1 24 Q 24 (f^3)
  width : Bound (inward 1 4) Q (-84)
  equation : localJac 16 24 P Q = MvPolynomial.C J*x K^39

theorem High.ready [CharZero K] [IsAlgClosed K] (h : High P Q f z J) :
    Ready (center z P) (center z Q) (f.comp (X+C z)) J := by
  have hv := h.opening
  have hn := mt (comp_X_add_C_eq_zero_iff (t := z)).mp h.monic.ne_zero
  refine ⟨⟨layer_border (by rw [border_center,h.first,pow_comp]) (pow_ne_zero _ hn) 16,
    ?_,?_⟩,layer_border (by rw [border_center,h.second,pow_comp]) (pow_ne_zero _ hn) 24,
    hv.q,centered_source h.equation z⟩
  · rw [order_pow hn,order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,h.heavy]
  obtain ⟨S,hS⟩ := hv.fan
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by rw [hS.count]; decide : 0 < S.card)
  refine ⟨_,u,?_,hS.degree,hS.order u hu⟩
  have ht := (row_center_starts h.unit.border_ne h.order).top (a := 1) (b := 4) hv.p
  refine ⟨ht,?_⟩
  exact (hv.p.border_reindex 1).symm

theorem small_of_mult (he : localJac 16 48 P R =
    S*localJac 16 24 P Q) (hj : localJac 16 24 P Q = MvPolynomial.C J*x K^39)
    (hs : Bound (inward 1 4) S (-84)) : Small P R := by
  constructor <;> rw [he,hj]
  · exact (bound_horizontal S).mul (((bound_x K _).pow 39).C_mul J)
  · exact hs.mul (((bound_x K _).pow 39).C_mul J)

namespace Ready

variable (h : Ready P Q f J)
include h

theorem residual : Small P (Q^2-P^3) := by
  apply small_of_mult (S := MvPolynomial.C (2:K)*Q) _ h.equation (h.width.C_mul _)
  have he := localJac_cancel (s := 3) (r := 2) (E := 16) (F := 24) (T := 48)
    (by decide) (by decide) 1 P Q
  rw [show (48-(2:ℕ)*(24:ℤ)).toNat = 0 by decide,
    show (48-(3:ℕ)*(16:ℤ)).toNat = 0 by decide,pow_zero,one_mul,one_mul,map_one,one_mul,
    one_mul,show 2-1 = (1:ℕ) from rfl,pow_one,← mul_assoc,Nat.cast_ofNat] at he
  exact he

theorem eighth : Small P (x K^8*(P*Q)) := by
  obtain ⟨G,u,hG,_,_⟩ := h.focus
  have hp : Bound (inward 1 4) P (-56) := hG.top.bound
  apply small_of_mult (S := x K^8*P) _ h.equation
    ((((bound_x K _).pow 8).mul hp).mono (by decide))
  have he := localJac_pad (by decide : (16:ℤ)+24 ≤ 48) 16 P (P*Q)
  rw [localJac_mul,show localJac 16 16 P P = 0 by unfold localJac; ring,
    zero_mul,zero_add] at he
  rw [mul_assoc]
  exact he

theorem last : Small P (x K^24*Q) := by
  apply small_of_mult (S := x K^24) _ h.equation (((bound_x K _).pow 24).mono (by decide))
  exact localJac_pad (by decide : (24:ℤ) ≤ 48) 16 P Q

end Ready

theorem middle (P : Plane K) : Small P (x K^16*P^2) := by
  have he := localJac_pad (by decide : (2:ℕ)*(16:ℤ) ≤ 48) 16 P (P^2)
  rw [localJac_pow,show localJac 16 16 P P = 0 by unfold localJac; ring,
    mul_zero,mul_zero] at he
  have ht : localJac 16 48 P (x K^16*P^2) = 0 := he
  constructor <;> rw [ht] <;> exact bound_zero _ _

end J2.SevenOrbit
