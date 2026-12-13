module

public import J2.GD.Double35.Pairs

/-! # The clock of the two conjugate pairs fixes the ratio of their squares -/

@[expose] public section
noncomputable section
namespace J2.GD.Double35
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {x y : K} {f S L : Polynomial K}

omit [CharZero K] in
theorem even_sum (hd : L.natDegree ≤ 2) (x : K) :
    L.eval x + L.eval (-x) = 2*(L.coeff 2*x^2+L.coeff 0) := by
  conv_lhs => rw [L.as_sum_range_C_mul_X_pow' (by omega : L.natDegree < 3)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,eval_add,eval_zero,eval_mul,eval_C,
    eval_pow,eval_X]
  ring

omit [CharZero K] in
theorem deriv (x y : K) (L : Polynomial K) :
    (derivative (X*(pair x*pair y)*L)).eval x =
      2*x^2*(x^2-y^2)*L.eval x := by
  rw [derivative_mul,derivative_mul,derivative_mul]
  simp only [eval_add,eval_mul,eval_X,eval_pair,sub_self,zero_mul,mul_zero,add_zero,zero_add]
  rw [pair,derivative_mul]
  simp only [derivative_sub,derivative_X,derivative_C,eval_add,eval_sub,eval_mul,
    eval_X,eval_C,eval_one,eval_zero]
  ring

theorem at_pair (h : Clock 7 9 f S 1) (hs : S = X*(pair x*pair y)*L)
    (hd : L.natDegree ≤ 2) (hz : ∀ z, z^2 = x^2 → f.rootMultiplicity z = 2) :
    10*x^2*(x^2-y^2)*(L.coeff 2*x^2+L.coeff 0) = 1 := by
  have hv (z : K) (he : z^2 = x^2) :
      10*x^2*(x^2-y^2)*L.eval z = 1 := by
    have hh := (h.at_root ((rootMultiplicity_pos h.nz).mp
      (by rw [hz z he]; decide : 0 < f.rootMultiplicity z))).2
    have hp : pair x = pair z := by
      rcases eq_or_eq_neg_of_sq_eq_sq z x he with rfl|rfl
      · rfl
      rw [pair,pair,neg_neg,mul_comm]
    rw [hz z he,hs,hp,deriv,he] at hh
    norm_num at hh
    linear_combination hh
  linear_combination (hv x rfl+hv (-x) (neg_sq _))/2 -
    5*x^2*(x^2-y^2)*even_sum hd x

theorem positions (h : Clock 7 9 f S 1) (hd : f.natDegree = 9)
    (hx : x ≠ 0) (hy : y ≠ 0) (hn : x^2 ≠ y^2) (h₀ : f.rootMultiplicity 0 = 1)
    (hp : ∀ z, z^2 = x^2 ∨ z^2 = y^2 → f.rootMultiplicity z = 2) :
    y^2 = 2*x^2 ∨ x^2 = 2*y^2 := by
  obtain ⟨hr,he⟩ := h.at_root ((rootMultiplicity_pos h.nz).mp (by omega : 0 < f.rootMultiplicity 0))
  have hS : X*(pair x*pair y) ∣ S := by
    simpa only [pow_one] using pair_product (n := 1) hx hy hn hr (by
      intro z hz
      rw [pow_one]
      exact dvd_iff_isRoot.mpr (h.at_root ((rootMultiplicity_pos h.nz).mp
        (by rw [hp z hz]; decide : 0 < f.rootMultiplicity z))).1)
  obtain ⟨L,hL⟩ := hS
  have hs : S.natDegree ≤ 7 := by
    by_contra! ht
    have := h.degree (by omega) (by omega)
    omega
  have hm := (pair_monic x).mul (pair_monic y)
  have hl : L.natDegree ≤ 2 := by
    rw [hL,natDegree_mul (monic_X.mul hm).ne_zero
      (show L ≠ 0 from fun hz => h.nonzero (by rw [hL,hz,mul_zero])),
      monic_X.natDegree_mul hm,(pair_monic x).natDegree_mul (pair_monic y),
      pair_degree,pair_degree,natDegree_X] at hs
    omega
  have h₁ := at_pair h hL hl (fun z hz => hp z (Or.inl hz))
  have h₂ := at_pair h (x := y) (y := x) (by rw [hL,mul_comm (pair x)]) hl
    (fun z hz => hp z (Or.inr hz))
  rw [h₀,hL,derivative_mul,derivative_mul] at he
  norm_num [eval_pair,← coeff_zero_eq_eval_zero] at he
  refine (mul_eq_zero.mp ?_).imp (fun h => sub_eq_zero.mp h) (fun h => sub_eq_zero.mp h)
  linear_combination -(y^4*h₁ + x^4*h₂ - 5*(x^2-y^2)^2*he)/2

end J2.GD.Double35
