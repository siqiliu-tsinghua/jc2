module

public import J2.OneTwentyEight.Split

/-! # The terminal pair of degrees 9 and 12

Vanishing of the residue would give a remainder of degree at most
seven. The two top coefficient identities then force the middle
coefficient of A to vanish.
-/

@[expose] public section
noncomputable section
namespace J2.OneTwentyEight
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {A B R : Polynomial K} {J : K}
  {P Q : Plane K}

set_option maxHeartbeats 1400000 in
theorem no_short (ha : A.natDegree = 9) (hb : B.natDegree = 12)
    (hag : ∀ i, i ≠ 1 → i ≠ 5 → i ≠ 9 → A.coeff i = 0)
    (hbg : ∀ i, i ≠ 0 → i ≠ 4 → i ≠ 8 → i ≠ 12 → B.coeff i = 0)
    (hj : 3*A*derivative B-4*derivative A*B = C J) (hn : J ≠ 0)
    (hr : R.natDegree ≤ 7) (hd : A ∣ B-R) : False := by
  obtain ⟨L,hL⟩ := hd
  have hA : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; contradiction
  have hB : B.coeff 12 ≠ 0 := by
    rw [← hb,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro h
    rw [h,natDegree_zero] at hb
    contradiction
  have hl : L.natDegree ≤ 3 := by
    by_cases h : L = 0
    · simp [h]
    have hh := natDegree_sub_le B R
    rw [hL,natDegree_mul hA h,ha] at hh
    omega
  have hL' (i : ℕ) (hi : 3 < i) : L.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hr' (i : ℕ) (hi : 7 < i) : R.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have ht := congrArg (fun p : Polynomial K => p.coeff 8) hL
  have hu := congrArg (fun p : Polynomial K => p.coeff 12) hL
  rw [mul_assoc,mul_assoc (4:Polynomial K)] at hj
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) hj
  have e₄ := congrArg (fun p : Polynomial K => p.coeff 4) hj
  have e₁₂ := congrArg (fun p : Polynomial K => p.coeff 12) hj
  have e₁₆ := congrArg (fun p : Polynomial K => p.coeff 16) hj
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₀ e₄ e₁₂ e₁₆ ht hu
  norm_num at e₀ e₄ e₁₂ e₁₆ ht hu
  simp (disch := decide) only [hag,hbg,hL',hr',mul_zero,zero_mul,add_zero,zero_add,sub_zero]
    at e₀ e₄ e₁₂ e₁₆ ht hu
  have h₁ : A.coeff 1 ≠ 0 := fun hz => hn (by simpa [hz] using e₀.symm)
  have h₅ : A.coeff 5 = 0 := by
    apply mul_right_cancel₀ hB
    linear_combination (1/4)*e₁₆ + 3*A.coeff 9*ht - 3*A.coeff 5*hu
  rw [h₅] at e₄ e₁₂
  have h₄ : B.coeff 4 = 0 := by
    apply mul_left_cancel₀ h₁
    linear_combination (1/8)*e₄
  rw [h₄] at e₁₂
  apply mul_ne_zero h₁ hB
  linear_combination (1/32)*e₁₂

theorem terminal (h : Chart P Q 3 4 10 5 3) (t : Tie P Q 3 4 3 13 4)
    (hv : Vanishes P (x K^24*Q) 9 96 37) : False := by
  obtain ⟨U,V,hp,hb,hr⟩ := hv
  have hw := hp.zoom (by decide) hb t.ap t.bp t.first
    (by decide : 13*9+253 ≤ 4*96)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [map_mul,map_pow,show zoom 13 4 (x K) = x K^4 from subst_x _ _,zoom_eq hq,← pow_mul,
    ← mul_assoc,← pow_add] at hw
  have ha := h.first.column_degree t.ap t.bp t.first
  have hb' := h.second.column_degree t.ap t.bp t.second
  obtain ⟨J,hn,hj⟩ := h.equation
  have he := congrArg border (inward_source t.first t.second hj)
  rw [border_localJac] at he
  norm_num at hw ha hb' he hr
  obtain ⟨r,c,_,hd,ht,hdv⟩ := hw.lead (by decide : 252 < 253) ha (by
    intro hz; rw [hz,natDegree_zero] at ha; contradiction)
    (by rw [mul_zero,sub_zero] : _-_*0 = x K^252*_)
  have hdeg : r.natDegree ≤ 7 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases hh : 9 ≤ j
    · exact (degree_lt_iff_coeff_zero r 9).mp hd j hh
    rw [show j = 8 by omega,ht,show (252:ℕ) = 4*37+13*8 from rfl,
      entry_zoom 13 (by decide : 0 < 4),hr,zero_mul]
  refine no_short ha hb' ?_ ?_ (J := (4:K)*J) ?_
    (mul_ne_zero (by norm_num) hn) hdeg hdv
  · intro i h₁ h₅ h₉
    by_cases hi : 9 < i
    · exact coeff_eq_zero_of_natDegree_lt (ha ▸ hi)
    apply t.first.column_gap
    omega
  · intro i h₀ h₄ h₈ h₁₂
    by_cases hi : 12 < i
    · exact coeff_eq_zero_of_natDegree_lt (hb' ▸ hi)
    apply t.second.column_gap
    omega
  · rw [map_mul]
    linear_combination he

end J2.OneTwentyEight
