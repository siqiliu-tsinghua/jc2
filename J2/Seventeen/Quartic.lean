module

public import J2.Seventeen.Column

/-! # The residual quartic of the seventeenfold mother -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial GD

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}
variable {T U S : K[X]}

structure Tail (H T : K[X]) : Prop where
  factor : H = X^17*T
  monic : T.Monic
  degree : T.natDegree = 4
  unit : T.coeff 0 ≠ 0

theorem Column.tail (h : Column 21 γ P Q R H J) : ∃ T, Tail H T := by
  obtain ⟨T,he,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at he
  have hm : T.Monic := (monic_X.pow 17).of_mul_monic_left (he ▸ h.monic)
  refine ⟨T,he,hm,?_,by rwa [coeff_zero_eq_eval_zero]⟩
  have hh := h.degree
  rw [he,natDegree_mul (monic_X.pow 17).ne_zero hm.ne_zero,natDegree_X_pow] at hh
  omega

theorem Tail.top (h : Tail H T) : T.coeff 4 = 1 := by
  rw [← h.degree,coeff_natDegree,h.monic.leadingCoeff]

theorem Tail.low (h : Tail H T) : H.coeff 17 = T.coeff 0 := by
  rw [h.factor,show 17 = 0+17 by rfl,coeff_X_pow_mul]

theorem Tail.clock (h : Tail H T) (e : Clock 2 6 H S 1) :
    34*(T*S)+2*(GD.radial T*S)-6*(T*GD.radial S) = X*T := by
  have ht := e.eqn
  rw [h.factor,derivative_mul,derivative_pow,derivative_X] at ht
  norm_num [map_ofNat] at ht
  apply mul_left_cancel₀ (pow_ne_zero 16 (X_ne_zero (R := K)))
  unfold GD.radial
  linear_combination ht

set_option maxHeartbeats 800000 in
theorem Tail.bend [CharZero K] (h : Tail H T) (e : Clock 2 6 H S 1)
    (ht : H.natDegree = 21) (h₁ : T.coeff 1 = 0) : T.coeff 2 ≠ 0 := by
  intro h₂
  have hs : S.natDegree ≤ 7 := by
    by_contra! hgt
    have := e.degree (by omega) (by omega)
    omega
  have hu (i : ℕ) (hi : 4 < i) : T.coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [h.degree]; exact hi)
  have hv (i : ℕ) (hi : 7 < i) : S.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hc (n : ℕ) := congrArg (fun F : K[X] => F.coeff n) (h.clock e)
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul] at hc
  have w₀ : S.coeff 0 = 0 := by
    have hw := hc 0
    norm_num [convolution,Finset.sum_range_succ,radial_coeff] at hw
    exact hw.resolve_left h.unit
  have hq (n : ℕ) := hc (n+1)
  simp only [coeff_X_mul] at hq
  have e1 := hq 0
  have e2 := hq 1
  have e3 := hq 2
  have e5 := hq 4
  have e6 := hq 5
  have e9 := hq 8
  norm_num [convolution,Finset.sum_range_succ,radial_coeff,h₁,h₂,h.top,w₀,
    hu 5 (by decide),hu 6 (by decide),hu 7 (by decide),hu 8 (by decide),hu 9 (by decide),
    hv 8 (by decide),hv 9 (by decide)] at e1 e2 e3 e5 e6 e9
  have q₂ : S.coeff 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (22:K) ≠ 0) h.unit)
    linear_combination e2
  have q₃ : S.coeff 3 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (16:K) ≠ 0) h.unit)
    linear_combination e3
  rw [q₂,q₃] at e6
  have q₆ : S.coeff 6 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2:K) ≠ 0) h.unit)
    linear_combination e6
  rw [q₂] at e5
  rw [q₆] at e9
  apply h.unit
  linear_combination 7/2*T.coeff 0*e5 - 9/2*e1 - 7/6*T.coeff 0^2*e9

end J2.Seventeen
