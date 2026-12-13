module

public import J2.Twin.Correction

/-! # Cancelling the four possible resonant rows in the first column -/

@[expose] public section
noncomputable section
namespace J2.Twin
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q W : Plane K} {f : Polynomial K}
    {J : K} {i j k : ℕ}

namespace Side
variable (h : Side P Q f J 5 4)
include h

omit [CharZero K] in
theorem relation (c : Correction K) (hx : x K^i ∣ c.value 5 P Q) (hi : i < 21) :
    RowRel 10 (30-i) (f^2) (coeffX (c.value 5 P Q) i) := by
  have hh : x K^21 ∣ localJac 10 30 P (c.value 5 P Q) := ⟨_,c.equation (n := 5) h.eqn⟩
  rw [← h.first]
  exact localJac_relation hx hh hi

theorem raise (h₀ : f.rootMultiplicity 0 = 1)
    (c : Correction K) (hx : x K^i ∣ c.value 5 P Q) (hl : i ≤ j) (hj : j ≤ 21)
    (gap : ∀ l, i ≤ l → l < j → ¬ (5:ℕ) ∣ l) : x K^j ∣ c.value 5 P Q := by
  apply dvd_raise hx hl
  intro l h₁ h₂ h₃ h₄
  have hh := (h.relation c h₃ (by omega)).orders (by decide) (h.monic.pow _).ne_zero h₄
    (by rw [Polynomial.natDegree_pow,h.degree]; decide) 0
  rw [order_pow h.monic.ne_zero,h₀] at hh
  apply gap l h₁ h₂
  omega

theorem adjust (c : Correction K) (hx : x K^i ∣ c.value 5 P Q) (hi : i < 21)
    (hk : 30-i = 5*(k:ℤ)) (hw : border W = f^k) :
    ∃ a : K, x K^(i+1) ∣ c.value 5 P Q-C a*(x K^i*W) := by
  obtain ⟨T,hT⟩ := hx
  have he := h.relation c ⟨T,hT⟩ hi
  rw [hT,coeffX_of_pad] at he
  have hf : RowRel 10 5 (f^2) f := by
    unfold RowRel
    rw [Polynomial.derivative_pow]
    norm_num [map_ofNat]; ring
  have hs := hf.pow k
  rw [mul_comm (k:ℤ),← hk] at hs
  obtain ⟨a,ha⟩ : ∃ a : K, border T = Polynomial.C a*f^k := by
    by_cases hn : border T = 0
    · exact ⟨0,by rw [hn,map_zero,zero_mul]⟩
    obtain ⟨a,_,ha⟩ := he.unique hs (by decide) (h.monic.pow _).ne_zero hn
      (h.monic.pow _).ne_zero
    exact ⟨a,ha⟩
  refine ⟨a,?_⟩
  rw [hT,pow_succ,mul_left_comm (C a),← mul_sub]
  exact mul_dvd_mul_left _ (x_dvd (by rw [map_sub,map_mul,border_C,hw,ha,sub_self]))

theorem choose (h₀ : f.rootMultiplicity 0 = 1) : ∃ c : Correction K, x K^21 ∣ c.value 5 P Q := by
  have h₁ : x K^1 ∣ (Correction.mk 0 0 0 0).value 5 P Q := by
    rw [pow_one]
    apply x_dvd
    simp [Correction.value,h.first,h.second,← pow_mul]
  have h₅ := h.raise h₀ _ h₁ (j := 5) (by decide) (by decide) (by intros; omega)
  obtain ⟨a,h₆⟩ := h.adjust _ h₅ (by decide) (k := 5) rfl
    (W := P*Q) (by rw [map_mul,h.first,h.second,← pow_add])
  have h₆' : x K^6 ∣ (Correction.mk a 0 0 0).value 5 P Q := by
    simpa [Correction.value] using h₆
  have h₁₀ := h.raise h₀ _ h₆' (j := 10) (by decide) (by decide) (by intros; omega)
  obtain ⟨b,h₁₁⟩ := h.adjust _ h₁₀ (by decide) (k := 4) rfl
    (W := P^2) (by rw [map_pow,h.first,← pow_mul])
  have h₁₁' : x K^11 ∣ (Correction.mk a b 0 0).value 5 P Q := by
    simpa [Correction.value] using h₁₁
  have h₁₅ := h.raise h₀ _ h₁₁' (j := 15) (by decide) (by decide) (by intros; omega)
  obtain ⟨c,h₁₆⟩ := h.adjust _ h₁₅ (by decide) (k := 3) rfl h.second
  have h₁₆' : x K^16 ∣ (Correction.mk a b c 0).value 5 P Q := by
    simpa [Correction.value] using h₁₆
  have h₂₀ := h.raise h₀ _ h₁₆' (j := 20) (by decide) (by decide) (by intros; omega)
  obtain ⟨d,h₂₁⟩ := h.adjust _ h₂₀ (by decide) (k := 2) rfl h.first
  exact ⟨⟨a,b,c,d⟩,by simpa [Correction.value] using h₂₁⟩

end Side
end J2.Twin
