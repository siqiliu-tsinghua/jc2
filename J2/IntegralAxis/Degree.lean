module

public import J2.IntegralAxis.Rows

/-! # The first correction cannot vanish at the quadratic fold -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

theorem br_theta (i l : ℕ) (A B : Polynomial K) :
    X*br i l A B = -GD.theta l i A B := by
  rw [br,GD.theta_eq]
  ring

theorem br_le (i l : ℕ) (A B : Polynomial K) :
    (br i l A B).natDegree ≤ A.natDegree+B.natDegree := by
  by_cases h : br i l A B = 0
  · simp [h]
  have he := GD.theta_le l i A B
  rw [← natDegree_neg,← br_theta,natDegree_X_mul h] at he
  omega

variable [CharZero K]

theorem br_degree {i l : ℕ} (ha : A ≠ 0) (hb : B ≠ 0)
    (hn : l*A.natDegree ≠ i*B.natDegree) :
    (br i l A B).natDegree+1 = A.natDegree+B.natDegree := by
  obtain ⟨hu,he⟩ := GD.theta_degree ha hb hn
  have hb' : br i l A B ≠ 0 := by
    intro h
    rw [← neg_ne_zero,← br_theta,h,mul_zero] at hu
    exact hu rfl
  rw [← natDegree_neg,← br_theta,natDegree_X_mul hb'] at he
  exact he

theorem nonzero_first (ha : A.natDegree = 15) (hb : B.natDegree = 20)
    (h₄ : variation 2 A B H I + br 2 3 F G = C v*X+C w)
    (h₀ : H*derivative T = C J*(X+C a)^3)
    (h₂ : 3*A*derivative T+br 1 2 H I = C (3*J)*((X+C a)^2*C c+(X+C a)*C b^2))
    (hj : J ≠ 0) (hf : F = 0) : False := by
  have hn : A ≠ 0 := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have h₁ : C J*(X+C a)^3 ≠ 0 := mul_ne_zero (C_ne_zero.mpr hj)
    (pow_ne_zero _ (ne_zero_of_natDegree_gt (show 0 < (X+C a).natDegree by simp)))
  have ht : derivative T ≠ 0 := by
    intro h
    rw [← h₀,h,mul_zero] at h₁
    exact h₁ rfl
  have hh := natDegree_le_of_dvd (show H ∣ C J*(X+C a)^3 by rw [← h₀]; exact dvd_mul_right ..) h₁
  rw [natDegree_C_mul hj,natDegree_pow,natDegree_X_add_C] at hh
  have hi : I.natDegree ≤ 10 := by
    by_contra! h
    have hl := br_degree (i := 3) (l := 2) hn
      (ne_zero_of_natDegree_gt (show 10 < I.natDegree from h)) (by omega)
    have he : br 3 2 A I = (C v*X+C w)-br 1 4 H B := by
      simp only [variation,show 3-2 = 1 by decide,show 4-2 = 2 by decide,hf] at h₄
      have hz : br 2 3 0 G = 0 := by simp [br]
      rw [hz,add_zero] at h₄
      exact eq_sub_of_add_eq (by rw [add_comm]; exact h₄)
    have hx : (C v*X+C w).natDegree ≤ 1 := by compute_degree!
    have hy := (natDegree_sub_le (C v*X+C w) (br 1 4 H B)).trans
      (max_le_max hx (br_le 1 4 H B))
    rw [← he] at hy
    omega
  have hx : (C (3*J)*((X+C a)^2*C c+(X+C a)*C b^2)).natDegree ≤ 2 := by compute_degree!
  have hy := (natDegree_sub_le _ _).trans (max_le_max hx (br_le 1 2 H I))
  rw [← h₂,add_sub_cancel_right,natDegree_mul (mul_ne_zero (by norm_num) hn) ht,
    natDegree_mul (by norm_num) hn] at hy
  omega

theorem Model.five_nonzero (h : Model 2 5 P Q R J) : coeffX P 2 ≠ 0 := by
  intro hf
  have hm := h.centered.third
  have ha : (coeffX P 3).natDegree = 15 := h.first.degree
  have hn : coeffX P 3 ≠ 0 := ne_zero_of_natDegree_gt (show 0 < (coeffX P 3).natDegree by omega)
  have ht : derivative (coeffX P 0) = 0 := by
    by_cases hz : coeffX P 0 = 0
    · rw [hz,map_zero]
    simp only [third,hf,mul_zero,zero_mul,sub_zero,zero_pow (by decide : 3 ≠ 0),add_zero] at hm
    rw [natDegree_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hz,
      natDegree_mul (by norm_num) (pow_ne_zero _ hn),natDegree_pow] at hm
    apply derivative_of_natDegree_zero
    omega
  obtain ⟨_,_,_,_,_,_,hh,h₀,h₂⟩ := h.five_rows
  obtain ⟨he,hl⟩ := low h₀ h₂ hf ht
  exact nonzero_first ha h.second.degree hh.second he hl h.jn hf

end J2.IntegralAxis
