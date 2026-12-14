module

public import J2.TwoFiftyTwo.Twenty.Limit
public import J2.TwoTwentyEight.SevenVariation
public import J2.Quintic.Shift

/-! # The two extremal numerators have the same divisor of degree six -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V R : Plane K} {E r : ℕ} {δ b z J B : K}
  {f L G : Polynomial K} {Z : Plane K} {i k : ℕ}

structure Cleared (P Q Z : Plane K) (B : K) : Prop where
  box : Moment.Box Z 7 21
  rel : x K^8 ∣ denom 2 B*Q-P*Z

theorem Cleared.shift (h : Cleared P Q Z B) :
    x K^8 ∣ center B (denom 2 B*Q)-center B P*center B Z := by
  have he := map_dvd (center B) h.rel
  rw [map_pow,show center B (x K) = x K from subst_x ..,map_sub,map_mul _ P] at he
  exact he

theorem Frame.ne (h : Frame P Q L B δ J) : border P ≠ 0 :=
  h.first.trans_ne (pow_ne_zero _ h.mother.monic_head.ne_zero)

theorem Cleared.low (c : Cleared P Q Z B) (h : Frame P Q L B δ J) :
    Bound (inward 1 2) (center B Z) (-14) := by
  have hn : (border (center B P)).coeff 14 ≠ 0 := by
    rw [border_coeff]
    exact MvPolynomial.mem_support_iff.mp (row_center_starts h.ne h.heavy_order).mem
  have hd : Bound (inward 1 2) (center B (denom 2 B)) (-7) := by
    rw [denom,map_mul,map_pow,map_pow,center,map_sub,subst_y,subst_C,add_sub_cancel_right]
    exact ((nonpos _ 1 2).mul ((bound_y _ _).pow 7)).mono (by decide)
  have hq : Bound (inward 1 2) (center B (denom 2 B*Q)) (-28) := by
    rw [map_mul]
    exact hd.mul h.heavyQ
  exact Moment.bound (N := 8) h.heavyP hq (by rw [wt_inward,idx_left,idx_right]; decide)
    hn (Eightfold.center_bound c.box.left B) c.shift

theorem Cleared.heavy (c : Cleared P Q Z B) (h : Frame P Q L B δ J) (hi : 2*i+k ≤ 14) :
    (X-C B)^k ∣ coeffX Z i := by
  have ht := TwoTwentyEight.weight_dvd (k := 14) (c.low h) hi
  rw [coeffX_center] at ht
  obtain ⟨G,hG⟩ := ht
  have he := congrArg (fun g : Polynomial K => g.comp (X-C B)) hG
  simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at he
  exact ⟨_,he⟩

theorem Cleared.origin [CharZero K] [IsAlgClosed K] (c : Cleared P Q Z B)
    (h : Frame P Q L B δ J) (hk : k ≤ 2) (hi : i < 6+k) : X^(2-k) ∣ coeffX Z i := by
  obtain ⟨T,_,ht⟩ := h.clear hk
  have ht' := dvd_mul_of_dvd_right ht (y K^(2-k))
  have hg : x K^(6+k) ∣ P*(Z-y K^(2-k)*T) := by
    have hd := dvd_sub ht' ((pow_dvd_pow _ (by omega : 6+k ≤ 8)).trans c.rel)
    rw [mul_sub,← mul_assoc,denom,← mul_assoc,← pow_add,Nat.sub_add_cancel hk] at hd
    convert hd using 1
    unfold denom
    ring
  have he := coeffX_eq (x_pow_cancel h.ne hg) hi
  rw [← show vertical (X^(2-k)) = y K^(2-k) by simp,coeffX_vertical_mul] at he
  exact ⟨_,he⟩

theorem fixed (hb : B ≠ 0) (hd : f.natDegree ≤ 6) (h₀ : X^2 ∣ f) (h₁ : (X-C B)^4 ∣ f) :
    ∃ a : K, f = X^2*(X-C B)^4*C a := by
  have hc : IsCoprime X (X-C B) := by
    simpa using (coprime_linear (z := (0:K)) (v := X-C B) (by simp [hb]))
  obtain ⟨p,rfl⟩ := hc.pow.mul_dvd h₀ h₁
  by_cases hp : p = 0
  · exact ⟨0,by rw [hp,map_zero]⟩
  have hm := (monic_X_pow 2).mul ((monic_X_sub_C B).pow 4)
  rw [natDegree_mul hm.ne_zero hp,natDegree_mul (monic_X_pow 2).ne_zero
    ((monic_X_sub_C B).pow 4).ne_zero,natDegree_X_pow,natDegree_pow,natDegree_X_sub_C] at hd
  exact ⟨p.coeff 0,by rw [← eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)]⟩

theorem Cleared.rigid [CharZero K] [IsAlgClosed K] (c : Cleared P Q Z B)
    (h : Frame P Q L B δ J) :
    (∃ a : K, coeffX Z 5 = X^2*(X-C B)^4*C a) ∧
    (∃ a : K, minor Z = X^2*(X-C B)^4*C a) := by
  obtain ⟨hd,hd'⟩ := h.degrees c.box c.rel
  have h₁ := c.origin h (k := 0) (i := 5) (by decide) (by decide)
  have h₂ := c.origin h (k := 1) (i := 6) (by decide) (by decide)
  have h₃ := c.heavy h (i := 5) (k := 4) (by decide)
  have h₄ := c.heavy h (i := 6) (k := 2) (by decide)
  refine ⟨fixed h.mother.bn hd h₁ h₃,fixed h.mother.bn hd' ?_ ?_⟩
  · exact dvd_sub (dvd_mul_of_dvd_left h₁ _)
      (by rw [show 2 = (2-1:ℕ)+(2-1) by decide,pow_add]; exact mul_dvd_mul h₂ h₂)
  · exact dvd_sub (dvd_mul_of_dvd_left h₃ _)
      (by rw [show 4 = 2+2 by decide,pow_add]; exact mul_dvd_mul h₄ h₄)

end J2.TwoFiftyTwo.Twenty
