module

public import J2.Direct.TwoRows

/-! # The five pivots and the low equations in degree 112 -/

@[expose] public section
namespace J2.Direct.Two

variable {K : Type*} [Field K] [CharZero K] {A M N B₁ B₂ B₃ B₄ B₅ : K}

/-- In the first branch two low equations suffice. -/
theorem first (h : Residual A M N B₁ B₂ B₃ B₄ (1/5)) : False := by
  obtain ⟨hn,_,f₈,f₇,f₆,f₅,f₄,f₃,f₂,_⟩ := h
  have hb₄ : B₄ = 2*A/5 := by linear_combination (-1/30)*f₈
  subst B₄
  have hb₃ : B₃ = A^2/5 := by linear_combination (-5/42)*f₇
  subst B₃
  have hb₂ : B₂ = -A^3/250+M/2 := by linear_combination (-1/210)*f₆
  subst B₂
  have hb₁ : B₁ = A*(A^3+175*M)/250 := by linear_combination (-1/210)*f₅
  subst B₁
  have hN : N = -3*A^2*(6*A^3+125*M)/3125 := by linear_combination (-1/35)*f₄
  subst N
  have ht : A^8 = 0 := by
    linear_combination (-96875/123)*A^2*f₃+(859375/287)*A*f₂
  exact hn (by rw [eq_zero_of_pow_eq_zero ht]; ring)

/-- The second branch uses all three low equations at weight eight. -/
theorem second (h : Residual A M N B₁ B₂ B₃ B₄ (2/5)) : False := by
  obtain ⟨hn,_,f₈,f₇,f₆,f₅,f₄,f₃,f₂,f₁⟩ := h
  have hb₄ : B₄ = 29*A/34 := by linear_combination (1/34)*f₈
  subst B₄
  have hb₃ : B₃ = 1085*A^2/2312 := by linear_combination (5/56)*f₇
  subst B₃
  have hb₂ : B₂ = 21*A^3/196520+4*M/5 := by linear_combination (1/350)*f₆
  subst B₂
  have hb₁ : B₁ = A*(-12441*A^3+194004544*M)/187087040 := by linear_combination (1/490)*f₅
  subst B₁
  have hN : N = 3*A^2*(1653*A^3+12716*M)/18708704 := by linear_combination (1/35)*f₄
  subst N
  have ht : A^8 = 0 := by
    linear_combination (23333439598904192/3829655686905)*A^2*f₃ -
      (6093654037006592/255310379127)*A*f₂ + (58102590489696256/3829655686905)*f₁
  exact hn (by rw [eq_zero_of_pow_eq_zero ht]; ring)

theorem impossible (h : Residual A M N B₁ B₂ B₃ B₄ B₅) : False := by
  rcases mul_eq_zero.mp h.top with hh|hh
  · have he : B₅ = 1/5 := by linear_combination (1/5)*hh
    exact first (he ▸ h)
  · have he : B₅ = 2/5 := by linear_combination (1/5)*hh
    exact second (he ▸ h)

theorem exclude [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (h : Branch P Q H z 16 5 7 12 4 4 1 4 3 3) : False := by
  obtain ⟨_,_,_,_,_,hh⟩ := rows two h
  obtain ⟨_,_,_,_,_,h',ha⟩ := hh.monic
  exact impossible (reduce h' ha)

end J2.Direct.Two
