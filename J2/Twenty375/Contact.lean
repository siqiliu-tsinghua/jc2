module

public import J2.Twenty375.Axis
public import J2.Twenty375.Split

/-! # Pole orders of the first row in the mixed chart -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v u γ α β x₀ x₁ : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable {g : K[X]}

private theorem original_row [CharZero K] [IsAlgClosed K] (h : Face 2 3 25 4 25 P Q f J)
    (hs : f.rootMultiplicity 0 = 5) (hp : Bound (inward 5 1) P (-50))
    (hd : x K^100 ∣ Q^2-P^3) (hn : (border G).eval 0 ≠ 0)
    (hi : i ≤ 30) (he : G^3*Q-P*R = x K^i*U) (hu : border U ≠ 0) :
    75 ≤ i+5*(border U).rootMultiplicity 0 ∨ 10 ≤ (border U).rootMultiplicity 0 := by
  have hf := h.monic.ne_zero
  have hg : border G ≠ 0 := fun e => hn (by rw [e,eval_zero])
  by_cases hi₀ : i = 0
  · subst i
    have hv : f^2 ∣ border U := by
      rw [pow_zero,one_mul] at he
      rw [← he,map_sub,map_mul,map_mul,h.first,h.second,pow_succ]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
    have hv' := rootMultiplicity_le_rootMultiplicity_of_dvd hu hv 0
    rw [order_pow hf,hs] at hv'
    exact .inr hv'
  have hv := congrArg border he
  rw [map_sub,map_mul,map_mul,map_pow,h.first,h.second,map_mul,map_pow,border_x,zero_pow hi₀,
    zero_mul,sub_eq_zero] at hv
  obtain ⟨V,hV⟩ := square_contact (G := G) (R := R) (h.first.trans_ne (pow_ne_zero _ hf))
    hd ⟨U,he⟩ (by omega)
  have hc : f*border V = 2*border U*(border G)^3 := by
    obtain ⟨W,hW⟩ := (pow_dvd_pow (x K) (show i+1 ≤ 100 by omega)).trans hd
    have ht : P^2*V = U*(G^3*Q+P*R)-G^6*x K*W := by
      apply mul_left_cancel₀ (pow_ne_zero i (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
      rw [mul_left_comm,← hV,mul_sub (x K^i),← mul_assoc (x K^i),← he]
      rw [pow_succ] at hW
      linear_combination -G^6*hW
    have hh := congrArg border ht
    rw [map_mul,map_pow,h.first,map_sub,map_mul,map_add,map_mul,map_mul,map_pow,
      h.second,h.first,← hv,map_mul,map_mul,border_x] at hh
    apply mul_right_cancel₀ (pow_ne_zero 3 hf)
    linear_combination hh
  have hv' : border V ≠ 0 := by
    intro e
    rw [e,mul_zero] at hc
    exact mul_ne_zero (mul_ne_zero (by norm_num) hu) (pow_ne_zero _ hg) hc.symm
  have hr : ErrorRow (G^6*P) i (border V) := ⟨by omega,hv',R,V,hV,rfl⟩
  have hh : Starts (G^6*P) (2*5) := by
    have hn' := mul_ne_zero (pow_ne_zero 6 hg) (pow_ne_zero 2 hf)
    exact ⟨by rw [map_mul,map_pow,h.first]; exact hn',
      by rw [← row_order_zero,map_mul,map_pow,h.first,rootMultiplicity_mul hn',order_pow hg,
        order_pow hf,rootMultiplicity_eq_zero hn,hs]⟩
  have he' := hr.order (a := 5) (b := 1) (by decide) hh (((nonpos G 5 1).pow 6).mul hp)
    (by decide)
  have ht := congrArg (fun p : K[X] => p.rootMultiplicity 0) hc
  rw [rootMultiplicity_mul (mul_ne_zero hf hv'),hs,
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (by norm_num : (2:K[X]) ≠ 0) hu)
      (pow_ne_zero _ hg)),rootMultiplicity_mul (mul_ne_zero (by norm_num) hu),
    rootMultiplicity_eq_zero (show (2:K[X]).eval 0 ≠ 0 by norm_num),
    order_pow hg,rootMultiplicity_eq_zero hn] at ht
  rw [← row_order_zero] at he'
  omega

theorem Fixed.row [CharZero K] [IsAlgClosed K] (h : Fixed P Q f z J a b) (hn : (border G).eval 0 ≠ 0)
    (he : G^3*Q-P*R = x K^i*U) (hu : border U ≠ 0) :
    i ≤ 30 ∧ 9 ≤ (border U).rootMultiplicity 0 ∧
      (i < 30 → 10 ≤ (border U).rootMultiplicity 0) := by
  have hl : i ≤ 30 := by
    by_contra! hh
    exact h.axis hn (he.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ hh) _)
  obtain ⟨w,hw,hp,_⟩ := h.arc
  have hv : translateY w (x K) = x K := subst_x _ _
  have hd := map_dvd (translateY w) h.hundred
  rw [map_pow,hv,map_sub,map_pow,map_pow] at hd
  have ht := congrArg (translateY w) he
  rw [map_sub,map_mul,map_mul,map_pow,map_mul,map_pow,hv] at ht
  have hh := original_row (h.toFace.move hw) h.small hp hd
    (by rwa [translateY_border hw] : (border (translateY w G)).eval 0 ≠ 0) hl ht
    (by rwa [translateY_border hw])
  rw [translateY_border hw] at hh
  omega

end J2.Twenty375
