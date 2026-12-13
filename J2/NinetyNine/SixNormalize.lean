module

public import J2.NinetyNine.SixRows

/-! # Removing the three resonant terms by changes of target coordinates -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.NinetyNine.Six

variable {K : Type*} [Field K] {P Q Z : Plane K} {f : Polynomial K} {J : K} {N : ℕ}

theorem gain {n : ℕ} (h : P = x K^n*Z) (hz : border Z = 0) :
    x K^(n+1) ∣ P := by
  rw [h,pow_succ]
  exact mul_dvd_mul_left _ (x_dvd hz)

theorem unpad_constant (P : Plane K) (n : ℕ) (a : K) (E : ℤ) :
    localJac E n P (C a*x K^n) = 0 := by
  have hh := localJac_pad (show 0 ≤ (n:ℤ) by omega) E P 1
  rw [sub_zero,Int.toNat_natCast,mul_one,show localJac E 0 P 1 = 0 by simp [localJac,radial],mul_zero] at hh
  rw [localJac_C_mul,hh,mul_zero]

variable [CharZero K]

theorem Frame.third (h : Frame N P Q f J) (hi : 3 < N) (hd : x K^3 ∣ Q^2-P^3) :
    ∃ a : K, Frame N P (Q-C a*(x K^3*P)) f J ∧ x K^4 ∣ (Q-C a*(x K^3*P))^2-P^3 := by
  obtain ⟨Z,hZ⟩ := hd
  obtain ⟨b,hb⟩ := h.resonance hi hZ (by decide : (18:ℤ)-3 = 3*5)
  let a := b/2
  have he : b = 2*a := (mul_div_cancel₀ b (by norm_num : (2:K) ≠ 0)).symm
  refine ⟨a,⟨h.sep,h.deg,h.first,by simp [h.second],h.jn,?_⟩,?_⟩
  · have ht := localJac_pad (by decide : (6:ℤ) ≤ 9) 6 P P
    rw [show localJac 6 6 P P = 0 by unfold localJac; ring,mul_zero] at ht
    rw [localJac_sub,h.equation,localJac_C_mul,show localJac 6 9 P (x K^3*P) = 0 from ht,
      mul_zero,sub_zero]
  · apply gain (n := 3) (Z := Z-2*C a*Q*P+C a^2*x K^3*P^2)
    · linear_combination hZ
    · simp [h.first,h.second,hb,he,map_ofNat]; ring

theorem Frame.sixth (h : Frame N P Q f J) (hi : 6 < N) (hd : x K^6 ∣ Q^2-P^3) :
    ∃ a : K, Frame N (P-C a*x K^6) Q f J ∧ x K^7 ∣ Q^2-(P-C a*x K^6)^3 := by
  obtain ⟨Z,hZ⟩ := hd
  obtain ⟨b,hb⟩ := h.resonance hi hZ (by decide : (18:ℤ)-6 = 3*4)
  let a := -b/3
  have he : b = -(3*a) := by rw [show 3*a = -b from mul_div_cancel₀ _ (by norm_num),neg_neg]
  refine ⟨a,⟨h.sep,h.deg,by simp [h.first],h.second,h.jn,?_⟩,?_⟩
  · have ht : localJac 9 6 Q (C a*x K^6) = 0 := unpad_constant _ 6 a _
    rw [← h.equation]
    unfold localJac radial at ht ⊢
    simp only [map_sub]
    linear_combination ht
  · apply gain (n := 6) (Z := Z+3*C a*P^2-3*C a^2*x K^6*P+C a^3*x K^12)
    · linear_combination hZ
    · simp [h.first,hb,he,map_ofNat]; ring

theorem Frame.ninth (h : Frame 10 P Q f J) (hd : x K^9 ∣ Q^2-P^3) :
    ∃ a : K, Frame 10 P (Q-C a*x K^9) f J ∧ x K^10 ∣ (Q-C a*x K^9)^2-P^3 := by
  obtain ⟨Z,hZ⟩ := hd
  obtain ⟨b,hb⟩ := h.resonance (by decide) hZ (by decide : (18:ℤ)-9 = 3*3)
  let a := b/2
  have he : b = 2*a := (mul_div_cancel₀ b (by norm_num : (2:K) ≠ 0)).symm
  refine ⟨a,⟨h.sep,h.deg,h.first,by simp [h.second],h.jn,?_⟩,?_⟩
  · rw [localJac_sub,h.equation,show localJac 6 9 P (C a*x K^9) = 0 from unpad_constant _ 9 _ _,
      sub_zero]
  · apply gain (n := 9) (Z := Z-2*C a*Q+C a^2*x K^9)
    · linear_combination hZ
    · simp [h.second,hb,he,map_ofNat]

theorem Frame.normalize [IsAlgClosed K] (h : Frame 10 P Q f J) :
    ∃ P' Q' Z L : Plane K, Frame 10 P' Q' f J ∧ Q'^2-P'^3 = x K^10*Z ∧
      x K^6 ∣ P-P' ∧ x K^6 ∣ Q-Q'-L*P := by
  have h₁ := h.next (by decide) (by decide) h.initial
  obtain ⟨a,h',h₃⟩ := h.third (by decide) (h.next (by decide) (by decide) h₁)
  have h₄ := h'.next (by decide) (by decide) h₃
  obtain ⟨b,h'',h₆⟩ := h'.sixth (by decide) (h'.next (by decide) (by decide) h₄)
  have h₇ := h''.next (by decide) (by decide) h₆
  obtain ⟨c,h''',Z,h₉⟩ := h''.ninth (h''.next (by decide) (by decide) h₇)
  exact ⟨_,_,Z,C a*x K^3,h''',h₉,⟨C b,by ring⟩,⟨C c*x K^3,by ring⟩⟩

end J2.NinetyNine.Six
