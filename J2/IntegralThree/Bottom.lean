module

public import J2.IntegralThree.High

/-! # The last two Jacobian rows contradict the degree of the angular polynomial -/

@[expose] public section
noncomputable section
namespace J2.IntegralThree
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] [CharZero K]
    {f g φ A B F G H I M N T : Polynomial K} {j h s u v w a b c d : K}
variable {P Q : Plane K} {R : Polynomial K} {J : K}

omit [CharZero K] in
theorem cap (i l : ℕ) {n : ℕ} (he : A.natDegree+B.natDegree ≤ n+1) :
    (br i l A B).natDegree ≤ n := by
  by_cases h : br i l A B = 0
  · simp [h]
  have hh := theta_le l i A B
  rw [← natDegree_neg,← br_theta,natDegree_X_mul h] at hh
  omega

omit [CharZero K] in
theorem last_rows (h₀ : coeffX (jac P Q) 0 = C J*(X+C c))
    (h₂ : coeffX (jac P Q) 2 = C d) (he : derivative (coeffX P 0) = 0) :
    coeffX P 1 * derivative (coeffX Q 0) = C J*(X+C c) ∧
    3*coeffX P 3*derivative (coeffX Q 0)+br 2 1 (coeffX P 2) (coeffX Q 1)+
      br 1 2 (coeffX P 1) (coeffX Q 2) = C d := by
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_dx,he] at h₀ h₂
  norm_num at h₀ h₂
  constructor
  · simpa using h₀
  norm_num [br]
  linear_combination h₂

theorem bottom (hr : Rows A B F G H I M N j h (C a) (C b))
    (ha : A.natDegree = 9) (hb : B.natDegree = 12) (hf : F.natDegree ≤ 5)
    (hg : G.natDegree < 12) (hm : derivative M = 0)
    (h₀ : H * derivative T = C J*(X+C c))
    (h₂ : 3*A*derivative T+br 2 1 F N+br 1 2 H I = C d) (hn : J ≠ 0) : False := by
  have hA := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hh : H.natDegree ≤ 1 ∧ derivative T ≠ 0 := by
    have he : (C J*(X+C c)).natDegree = 1 := by rw [natDegree_C_mul hn,natDegree_X_add_C]
    rw [← h₀] at he
    have hd := ne_zero_of_natDegree_gt (show 0 < (H * derivative T).natDegree by omega)
    obtain ⟨hH,hT⟩ := mul_ne_zero_iff.mp hd
    rw [natDegree_mul hH hT] at he
    exact ⟨by omega,hT⟩
  have hi : I.natDegree ≤ 7 := by
    by_contra! hu
    have ht := br_degree (i := 3) (l := 2) hA (ne_zero_of_natDegree_gt hu) (by omega)
    have he : br 3 2 A I = C a-br 1 4 H B-br 2 3 F G := by
      have hw := hr.second
      norm_num [variation] at hw
      linear_combination hw
    have h₁ := cap (A := H) (B := B) 1 4 (n := 12) (by omega)
    have h₃ := cap (A := F) (B := G) 2 3 (n := 15) (by omega)
    have hd := (natDegree_sub_le _ _).trans (max_le_max
      ((natDegree_sub_le (C a) _).trans (max_le_max (natDegree_C _).le h₁)) h₃)
    rw [← he] at hd
    omega
  have hn' : N.natDegree ≤ 3 := by
    by_contra! hu
    have ht := br_degree (i := 3) (l := 1) hA (ne_zero_of_natDegree_gt hu) (by omega)
    have he : br 3 1 A N = C b-br 2 2 F I-br 1 3 H G := by
      have hw := hr.third
      have hz : br 0 4 M B = 0 := by simp [br,hm]
      norm_num [variation,hz] at hw
      linear_combination hw
    have h₁ := cap (A := F) (B := I) 2 2 (n := 11) (by omega)
    have h₃ := cap (A := H) (B := G) 1 3 (n := 11) (by omega)
    have hd := (natDegree_sub_le _ _).trans (max_le_max
      ((natDegree_sub_le (C b) _).trans (max_le_max (natDegree_C _).le h₁)) h₃)
    rw [← he] at hd
    omega
  have hd := (natDegree_sub_le _ _).trans (max_le_max
    ((natDegree_sub_le (C d) _).trans (max_le_max (natDegree_C _).le (br_le 1 2 H I))) (br_le 2 1 F N))
  rw [← h₂,add_sub_cancel_right,add_sub_cancel_right,
    natDegree_mul (mul_ne_zero (by norm_num) hA) hh.2,natDegree_mul (by norm_num) hA] at hd
  omega

theorem impossible (r : Model 6 3 P Q R J) : False := by
  obtain ⟨j,h,a,b,c,d,hj,hr,h₀,h₂⟩ := sources r
  have hf := first_bound r hj hr
  have ha : (coeffX P 3).natDegree = 9 := r.first.degree
  have hn := ne_zero_of_natDegree_gt (show 0 < (coeffX P 3).natDegree by omega)
  have hh : (coeffX P 1).natDegree ≤ 3 := by
    by_cases hz : coeffX P 1 = 0
    · simp [hz]
    have hx := (natDegree_add_le _ _).trans (max_le_max r.centered.second
      (natDegree_pow_le (p := coeffX P 2) (n := 2)))
    rw [IntegralAxis.second,sub_add_cancel,natDegree_mul (mul_ne_zero (by norm_num) hn) hz,
      natDegree_mul (by norm_num) hn] at hx
    omega
  have hm : derivative (coeffX P 0) = 0 := by
    by_cases hz : coeffX P 0 = 0
    · rw [hz,map_zero]
    have ht := r.centered.third
    have hd : (27*coeffX P 3^2*coeffX P 0).natDegree ≤ 18 := by
      rw [show 27*coeffX P 3^2*coeffX P 0 = third P-2*coeffX P 2^3+
        9*coeffX P 3*coeffX P 2*coeffX P 1 by rw [third]; ring]
      compute_degree!
      omega
    rw [natDegree_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hz,
      natDegree_mul (by norm_num) (pow_ne_zero _ hn),natDegree_pow] at hd
    apply derivative_of_natDegree_zero
    omega
  obtain ⟨he,hl⟩ := last_rows h₀ h₂ hm
  exact bottom hr ha r.second.degree hf (r.second.low 3 (by decide)) hm he hl r.jn

end J2.IntegralThree
