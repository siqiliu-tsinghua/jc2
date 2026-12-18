module

public import J2.Fourteen345.Certificate
public import J2.Poles.Face

/-! # The derivative of the four light factors at the heavy center -/

@[expose] public section
noncomputable section
namespace J2.Fourteen345
open Polynomial Check Poles

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K}
    {A B f : K[X]} {J : K}

open Elim in
theorem Light.impossible (h : Light A B) : False := by
  obtain ⟨σ,hp,hn⟩ := Elim.encode h
  have he := congrArg (Check.eval σ) checked
  rw [Check.eval_add,eval_times,value_one,Check.eval_mul,(equations hp).grouped,add_zero,
    Int.cast_neg,Int.cast_natCast,mul_one] at he
  have hc : (Elim.multiple : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
  have ht : Check.eval σ fourth ≠ 0 := by
    simp only [fourth,sqr,Check.eval_mul]
    exact mul_ne_zero (mul_ne_zero hn hn) (mul_ne_zero hn hn)
  exact mul_ne_zero (neg_ne_zero.mpr hc) (mul_ne_zero ht ht) he

theorem first_ne (h : Face 4 5 3 2 18 P Q f J) (hz : f.rootMultiplicity 0 = 14)
    (hA : f = X^14*A) (hn : A.eval 0 ≠ 0) : A.coeff 1 ≠ 0 := by
  intro h₁
  have ha : A ≠ 0 := fun e => hn (by rw [e,eval_zero])
  have hd := h.degree
  rw [hA,natDegree_mul (pow_ne_zero _ X_ne_zero) ha,natDegree_X_pow] at hd
  have hn' : A.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  obtain ⟨S,hs⟩ := h.clock
  have hS : S.natDegree ≤ 12 := by
    by_contra! hl
    have := hs.degree (by rw [h.degree]; decide) (by omega)
    rw [h.degree] at this
    omega
  have hx := (hs.at_root ((rootMultiplicity_pos hs.nz).mp
    (show 0 < f.rootMultiplicity 0 by omega))).1
  obtain ⟨B,hB⟩ := X_dvd_iff.mpr (show S.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero]; exact hx)
  have hb : B ≠ 0 := fun e => hs.nonzero (by rw [hB,e,mul_zero])
  rw [hB,natDegree_mul X_ne_zero hb,natDegree_X] at hS
  have he := hs.at_factor (z := 0) (k := 14) (g := A) (by rwa [map_zero,sub_zero])
  rw [hB,derivative_mul,derivative_X,map_zero,sub_zero,map_one] at he
  norm_num at he
  let c := (A.coeff 0)⁻¹
  apply Light.impossible (A := C c*A) (B := 25*B)
  refine ⟨by rw [natDegree_C_mul (inv_ne_zero hn')]; omega,?_,?_,?_,?_⟩
  · simpa only [map_ofNat] using (natDegree_C_mul_le (25:K) B).trans (by omega : B.natDegree ≤ 11)
  · rw [coeff_C_mul]
    exact inv_mul_cancel₀ hn'
  · rw [coeff_C_mul,h₁,mul_zero]
  rw [derivative_mul,derivative_C,derivative_mul,derivative_ofNat]
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  linear_combination 25*C c*he

theorem top {m : ℕ} (hm : m = 15 ∨ m = 18) (h : Face 4 5 3 2 m P Q f J) (hz : f.rootMultiplicity 0 = 14) :
    (border P).coeff 57 ≠ 0 := by
  obtain ⟨A,hA,hn⟩ := order_factor h.monic.ne_zero 0
  rw [hz,map_zero,sub_zero] at hA
  have hh : A.coeff 1 ≠ 0 := by
    rcases hm with rfl|rfl
    · have ha : A ≠ 0 := fun e => hn (by rw [e,eval_zero])
      have hd := h.degree
      rw [hA,natDegree_mul (pow_ne_zero _ X_ne_zero) ha,natDegree_X_pow] at hd
      rw [← show A.natDegree = 1 by omega,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr ha
    exact first_ne h hz hA hn
  rw [h.first,hA,mul_pow,← pow_mul,show 57 = 1+14*4 by decide,coeff_X_pow_mul]
  rw [show A^4 = A*A*(A*A) by ring,mul_coeff_one,mul_coeff_one,mul_coeff_zero]
  have h₀ : A.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  convert mul_ne_zero (mul_ne_zero (by norm_num : (4:K) ≠ 0) (pow_ne_zero 3 h₀)) hh using 1
  ring

end J2.Fourteen345
