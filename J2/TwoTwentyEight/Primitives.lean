module

public import J2.GD.Flux.TwoFactor
public import J2.TwoTwentyEight.Rows

/-! # The two flux equations for the double sevenfold column -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {Z : Plane K} {ε : K} {i k l : ℕ} {D E U V : Polynomial K}

theorem Mother.coprime (hm : Mother f M) (h : Twin P Q R f J) :
    IsCoprime (span K) (derivative (span K)*M) ∧
      IsCoprime M (derivative M*span K) := by
  obtain ⟨T,_,he⟩ := hm.clock h
  constructor
  · refine ⟨-derivative M*T-4*M*derivative T,17*T,?_⟩
    linear_combination he
  · refine ⟨17*derivative (span K)*T-4*span K*derivative T,-T,?_⟩
    linear_combination he

abbrev firstOp (M : Polynomial K) := twoFactor 2 9 1 (span K) M
abbrev secondOp (M : Polynomial K) := twoFactor 4 19 5 (span K) M

theorem Rows.first_primitive (r : Rows P M D E) (hm : Mother f M) (h : Twin P Q R f J) :
    ∃ U, firstOp M U = D := by
  obtain ⟨t,S,_,g⟩ := inverseJet (by decide : 0 < 4) h.first 18
  obtain ⟨W,hw⟩ := g.first_shift (d := 2) (F := 12) (l := 17) h.monic.ne_zero
    (by decide) (by decide) h.equation
  obtain ⟨h₁,h₂⟩ := hm.coprime h
  apply GD.descend (e := 7) (n := t) (W := 8*span K*W) span_monic.ne_zero hm.monic.ne_zero h₁ h₂
    (by decide) (by decide) (mul_ne_zero (by norm_num : (3:K) ≠ 0) h.jn)
  rw [pow_succ f t,r.first,hm.factor,derivative_mul,derivative_pow] at hw
  rw [twoFactor,derivative_mul,derivative_mul,derivative_ofNat]
  norm_num [map_ofNat,map_mul] at hw ⊢
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 19 span_monic.ne_zero)
    (pow_ne_zero 2 hm.monic.ne_zero))
  linear_combination hw

theorem Rows.second_primitive (r : Rows P M D E) (hm : Mother f M) (h : Twin P Q R f J) :
    ∃ V, secondOp M V = 9*D^2-16*E := by
  obtain ⟨t,S,_,g⟩ := inverseJet (by decide : 0 < 8) h.first 19
  obtain ⟨W,hw⟩ := g.second_shift (d := 1) (F := 12) (l := 17) h.monic.ne_zero
    (by decide) (by decide) h.equation
  obtain ⟨h₁,h₂⟩ := hm.coprime h
  apply GD.descend (e := 7) (n := t) (W := 256*span K^3*M*W) span_monic.ne_zero
    hm.monic.ne_zero h₁ h₂ (by decide) (by decide)
    (mul_ne_zero (by norm_num : (-7:K) ≠ 0) h.jn)
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 31 span_monic.ne_zero)
    (pow_ne_zero 3 hm.monic.ne_zero))
  rw [pow_succ f t,r.first,r.second,hm.factor,derivative_mul,derivative_pow] at hw
  rw [twoFactor,derivative_mul,derivative_mul,derivative_mul,derivative_ofNat,derivative_pow]
  norm_num [map_ofNat,map_mul] at hw ⊢
  linear_combination hw

omit [IsAlgClosed K] in
theorem Rows.remainder (r : Rows P M D E) (hv : secondOp M V = 9*D^2-16*E) :
    M ∣ span K*derivative M*V+D^2 := by
  obtain ⟨T,hT⟩ := r.light
  have hu : IsUnit (5:Polynomial K) := by
    rw [← Nat.cast_ofNat,← C_eq_natCast,isUnit_C,isUnit_iff_ne_zero]
    norm_num
  apply hu.dvd_mul_left.mp
  refine ⟨4*span K*derivative V-19*derivative (span K)*V+4*T,?_⟩
  unfold secondOp twoFactor at hv
  norm_num at hv
  linear_combination -hv+4*hT

end J2.TwoTwentyEight
