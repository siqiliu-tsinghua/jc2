module

public import J2.SevenPair.Mother
public import J2.Moment.ModelCharts
public import J2.Eightfold.Full
public import J2.OneSixtyFive.Quotients

/-! # Simultaneously clearing the sixth powers at both roots in the two quotient expansions -/

@[expose] public section
noncomputable section
namespace J2.SevenPair
open Polynomial Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q R H A B Z : Plane K} {f M T W : Polynomial K}
    {J a b z ε u v w : K} {i j k l n : ℕ}

open Moment

def both (K : Type*) [Field K] := vertical (span K^6)

theorem both_monic : MonicY (both K) 12 :=
  monic_vertical (span_monic.pow 6) (by rw [natDegree_pow,span_degree])

theorem both_at (e : EndPoint z ε) :
    center z (both K) = y K^6*(y K+MvPolynomial.C ε)^6 := by
  rw [both,center_vertical,pow_comp,e.shift,mul_pow,map_mul,map_pow,map_pow,
    vertical_X,map_add,vertical_X,vertical_C]

theorem both_bound (e : EndPoint z ε) :
    Bound (inward 2 5) (center z (both K)) (-12) := by
  rw [both_at e]
  have hl : Bound (inward 2 5) (y K+MvPolynomial.C ε) 0 :=
    ((bound_y K _).mono (by decide)).add (bound_C _ _)
  exact (((bound_y K _).pow 6).mul (hl.pow 6)).mono (by decide)

abbrev precision (n : ℕ) := 200 + 10*n

structure Clearance (n : ℕ) (P Q A B : Plane K) : Prop where
  boxA : Box A 5 (n+12)
  boxB : Box B 8 (2*n+12)
  divA : x K^6 ∣ both K*P^2-Q*A
  divB : x K^9 ∣ both K*Q-P*B

abbrev Cleared (P Q A B : Plane K) := Clearance 15 P Q A B

theorem TwoEnds.flip (h : TwoEnds n P Q f J) : Source Q P 15 9 2 := by
  refine ⟨-J,?_⟩
  change localJac 15 9 _ _ = MvPolynomial.C (-J)*x K^22
  have hh : localJac 9 15 P Q = MvPolynomial.C J*x K^22 := h.equation
  rw [map_neg]
  unfold localJac at hh ⊢
  linear_combination -hh

variable [CharZero K] [IsAlgClosed K]

theorem TwoEnds.quietA (h : TwoEnds n P Q f J) (m : Model Q R W (5*n) (precision n)) :
    Quiet R (along W*(both K*P^2)) (5*n) 6 := by
  have hn := h.pos
  apply m.charts (r := 96) (by unfold precision; omega) (by omega) (by decide : 0 < 2)
    (by decide : 0 < 5) (show PowerSource Q (both K*P^2) 15 18 2 from
      ⟨P,9,2,dvd_mul_left _ _,rfl,h.flip⟩)
  intro z k hk ht
  rw [h.second,order_pow h.monic.ne_zero] at ht
  by_cases hd : ∃ ε, EndPoint z ε
  · obtain ⟨ε,e⟩ := hd
    left
    rw [h.order e] at ht
    subst k
    refine ⟨(h.tie e).second,?_,fun i hi => by omega⟩
    rw [map_mul,map_pow]
    exact ((both_bound e).mul ((h.tie e).first.pow 2)).mono (by decide)
  have hh := h.simple z (fun he => hd ⟨_,Or.inl ⟨he,rfl⟩⟩) (fun he => hd ⟨_,Or.inr ⟨he,rfl⟩⟩)
  rw [show k = 5 by omega]
  exact .inr ⟨by decide,fun i hi => by omega⟩

theorem TwoEnds.quietB (h : TwoEnds n P Q f J) (m : Model P R W (3*n) (precision n)) :
    Quiet R (along W*(both K*Q)) (3*n) 9 := by
  have hn := h.pos
  apply m.charts (r := 82) (by unfold precision; omega) (by omega) (by decide : 0 < 2)
    (by decide : 0 < 5) (h.source.multiple _)
  intro z k hk ht
  rw [h.first,order_pow h.monic.ne_zero] at ht
  by_cases hd : ∃ ε, EndPoint z ε
  · obtain ⟨ε,e⟩ := hd
    left
    rw [h.order e] at ht
    subst k
    refine ⟨(h.tie e).first,?_,fun i hi => by omega⟩
    rw [map_mul]
    exact ((both_bound e).mul (h.tie e).second).mono (by decide)
  have hh := h.simple z (fun he => hd ⟨_,Or.inl ⟨he,rfl⟩⟩) (fun he => hd ⟨_,Or.inr ⟨he,rfl⟩⟩)
  rw [show k = 3 by omega]
  exact .inr ⟨by decide,fun i hi => by omega⟩

theorem TwoEnds.clear (h : TwoEnds n P Q f J) : ∃ A B, Clearance n P Q A B := by
  have hn := h.pos
  obtain ⟨R,W,m⟩ := model h.hq h.other (precision n)
  obtain ⟨A,hy,hx,hA⟩ := m.clear (by omega) (by unfold precision; omega : 6 ≤ precision n)
    (both_monic.bound.mul (h.hp.pow 2)) (h.quietA m)
  obtain ⟨S,V,t⟩ := model h.hp h.top (precision n)
  obtain ⟨B,hy',hx',hB⟩ := t.clear (by omega) (by unfold precision; omega : 9 ≤ precision n)
    (both_monic.bound.mul h.hq) (h.quietB t)
  exact ⟨A,B,⟨hx,hy.mono (by push_cast; omega)⟩,⟨hx',hy'.mono (by push_cast; omega)⟩,hA,hB⟩

theorem Clearance.local_bounds (c : Clearance n P Q A B) (h : TwoEnds n P Q f J) (e : EndPoint z ε) :
    Bound (inward 2 5) (center z A) (-26) ∧ Bound (inward 2 5) (center z B) (-40) := by
  have hp : (border (center z P)).coeff 21 ≠ 0 := by
    apply OneSixtyFive.Seven.first_coeff _ (by
      rw [border_center,h.first,pow_comp]
      exact pow_ne_zero _ (mt comp_X_add_C_eq_zero_iff.mp h.monic.ne_zero))
    rw [border_center,h.first,order_comp (pow_ne_zero _ h.monic.ne_zero) (by simp),
      order_pow h.monic.ne_zero,eval_add,eval_X,eval_C,zero_add,h.order e]
  have hq : (border (center z Q)).coeff 35 ≠ 0 := by
    apply OneSixtyFive.Seven.first_coeff _ (by
      rw [border_center,h.second,pow_comp]
      exact pow_ne_zero _ (mt comp_X_add_C_eq_zero_iff.mp h.monic.ne_zero))
    rw [border_center,h.second,order_comp (pow_ne_zero _ h.monic.ne_zero) (by simp),
      order_pow h.monic.ne_zero,eval_add,eval_X,eval_C,zero_add,h.order e]
  have h₁ := map_dvd (center z) c.divA
  have h₂ := map_dvd (center z) c.divB
  simp only [map_pow,show center z (x K) = x K from subst_x ..,map_sub,map_mul] at h₁ h₂
  have t := h.tie e
  exact ⟨Moment.bound (N := 6) t.second ((both_bound e).mul (t.first.pow 2))
      (by rw [wt_inward,idx_left,idx_right]; decide) hq (Eightfold.center_bound c.boxA.left z) h₁,
    Moment.bound (N := 9) t.first ((both_bound e).mul t.second)
      (by rw [wt_inward,idx_left,idx_right]; decide) hp (Eightfold.center_bound c.boxB.left z) h₂⟩

omit [CharZero K] [IsAlgClosed K] in
theorem both_dvd (h : ∀ z ε : K, EndPoint z ε →
    Bound (inward 2 5) (center z P) (-(k:ℤ))) (hk : 5*i+2*l ≤ k+1) :
    span K^l ∣ coeffX P i := by
  have hd (z ε : K) (e : EndPoint z ε) : X^l ∣ (coeffX P i).comp (X+C z) := by
    rw [← coeffX_center]
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [coeffX_coeff]
    by_contra hn
    have := h z ε e _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at this
    omega
  exact span_dvd (hd 0 _ (.inl ⟨rfl,rfl⟩)) (hd 1 _ (.inr ⟨rfl,rfl⟩))

end J2.SevenPair
