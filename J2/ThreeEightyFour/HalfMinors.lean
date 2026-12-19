module

public import J2.ThreeEightyFour.HalfReadings

/-! # The first constraints on the four diagonal moments -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {M : ℕ → K[X]} {x y z t w v p r : K}

omit [CharZero K] [IsAlgClosed K] in
theorem Readings.divide (h : Readings M w v r p x y z t)
    {i j : ℕ} (hj : j ≤ 4) (hi : 2*i ≤ 25+j) : X^i ∣ M j :=
  X_pow_dvd_iff.mpr fun _ hk => h.low _ hj _ (by omega)

omit [CharZero K] [IsAlgClosed K] in
private theorem low_first {A B : K[X]} :
    (A*B).coeff 1 = A.coeff 0*B.coeff 1+A.coeff 1*B.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => A.coeff j*B.coeff k)]
  simp [Finset.sum_range_succ]

omit [CharZero K] [IsAlgClosed K] in
theorem Readings.constraints (h : Readings M w v r p x y z t) (m : Cap M) :
    (M 0).coeff 13 = 0 ∧
    x*(M 2).coeff 14 = (M 1).coeff 13^2 ∧
    x^2*y*(M 4).coeff 15-x^2*(M 3).coeff 14^2+2*x*(M 1).coeff 13*y*(M 3).coeff 14-
      3*y^2*(M 1).coeff 13^2 = 0 := by
  have h₀ := coeff_eq_zero_of_natDegree_lt (m.first.trans_lt (by decide : 12 < 13))
  have h₂ := coeff_eq_zero_of_natDegree_lt (m.second.trans_lt (by decide : 25 < 26))
  have h₃ := coeff_eq_zero_of_natDegree_lt (m.third.trans_lt (by decide : 39 < 40))
  refine ⟨h₀,?_⟩
  obtain ⟨A,hA⟩ := h.divide (j := 0) (i := 12) (by decide) (by decide)
  obtain ⟨B,hB⟩ := h.divide (j := 1) (i := 13) (by decide) (by decide)
  obtain ⟨C,hC⟩ := h.divide (j := 2) (i := 13) (by decide) (by decide)
  obtain ⟨D,hD⟩ := h.divide (j := 3) (i := 14) (by decide) (by decide)
  obtain ⟨E,hE⟩ := h.divide (j := 4) (i := 14) (by decide) (by decide)
  have ha := h.base
  have hc := h.left
  have he := h.right
  rw [hA,show 12 = 0+12 by rfl,coeff_X_pow_mul] at ha
  rw [hA,show 13 = 1+12 by rfl,coeff_X_pow_mul] at h₀
  rw [hC,show 13 = 0+13 by rfl,coeff_X_pow_mul] at hc
  rw [hE,show 14 = 0+14 by rfl,coeff_X_pow_mul] at he
  have d₂ : principalDet M 2 = X^25*(A*C-X*(B*B)) := by
    norm_num [principalDet,Matrix.det_fin_two,block,hA,hB,hC]; ring
  have d₃ : principalDet M 3 =
      X^39*(A*C*E-C*C*C+X*(B*C*D+B*C*D-B*B*E-A*D*D)) := by
    norm_num [principalDet,Matrix.det_fin_three,block,hA,hB,hC,hD,hE]; ring
  rw [d₂,show 26 = 1+25 by rfl,coeff_X_pow_mul] at h₂
  rw [d₃,show 40 = 1+39 by rfl,coeff_X_pow_mul] at h₃
  rw [coeff_sub,coeff_X_mul] at h₂
  rw [coeff_add,coeff_X_mul] at h₃
  simp only [coeff_add,coeff_sub,low_first,mul_coeff_zero,ha,hc,he,h₀] at h₂ h₃
  rw [hB,hC,hD,hE,show 15 = 1+14 by rfl,show 14 = 1+13 by rfl,
    show 13 = 0+13 by rfl]
  simp only [coeff_X_pow_mul]
  constructor
  · linear_combination h₂
  linear_combination x*h₃+(3*y^2-x*z)*h₂

omit [CharZero K] [IsAlgClosed K] in
/-- When the next two diagonal entries vanish, the first ratio propagates
through the fourth moment, even if its higher coefficients are unknown. -/
theorem Readings.flat (h : Readings M w v r p x 0 0 t) (m : Cap M) (hx : x ≠ 0) :
    (M 4).coeff 15 = 0 := by
  have hn : M 0 ≠ 0 := by intro e; apply hx; rw [← h.base,e,coeff_zero]
  have h₀ := h.divide (j := 0) (i := 12) (by decide) (by decide)
  obtain ⟨L,hL,hl⟩ := first_ratio m.first h₀ hn
    (h.divide (j := 1) (i := 12+1) (by decide) (by decide))
  have h₂ : X^14 ∣ M 2 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases e : i = 13
    · exact e ▸ h.left
    exact h.low _ (by decide) _ (by omega)
  have h₃ : X^15 ∣ M 3 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases e : i = 14
    · subst i; simp [h.b₃]
    exact h.low _ (by decide) _ (by omega)
  have h₄ : X^15 ∣ M 4 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases e : i = 14
    · exact e ▸ h.right
    exact h.low _ (by decide) _ (by omega)
  have l₂ : M 2 = M 0*L^2 := by
    apply principal_step (n := 1) (i := 12) (k := 14) hn _ (m.second.trans_lt (by decide))
      h₀ (dvd_sub h₂ (progression h₀ hL 2))
    intro j hj
    interval_cases j <;> simp [hl]
  have l₃ : M 3 = M 0*L^3 := by
    apply principal_step (n := 2) (i := 12) (k := 15) hn _ (m.third.trans_lt (by decide))
      h₀ (dvd_sub h₃ (progression h₀ hL 3))
    intro j hj
    interval_cases j <;> simp [hl,l₂]
  have l₄ : M 4 = M 0*L^4 := by
    apply principal_step (n := 3) (i := 12) (k := 15) hn _ (m.fourth.trans_lt (by decide))
      h₀ (dvd_sub h₄ ((pow_dvd_pow _ (by decide : 15 ≤ 16)).trans (progression h₀ hL 4)))
    intro j hj
    interval_cases j <;> simp [hl,l₂,l₃]
  rw [l₄]
  exact X_pow_dvd_iff.mp (progression h₀ hL 4) _ (by decide)

end J2.ThreeEightyFour.Half
