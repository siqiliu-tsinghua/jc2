module

public import J2.TwoFiftyTwo.LevelTwo.Cubic

/-! # The three cubic orbits with independent zero values -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.LevelTwo

variable {K : Type*} [Field K] [CharZero K] {a b c x y z : K}

theorem one_term (ha : equation a) (hx : x^2*slope a^3 = 9) : 1+x ≠ 0 := by
  have hh := spectrum ha
  rw [← read_amplitude ha hx] at hh
  intro he
  rw [eq_neg_of_add_eq_zero_right he] at hh
  norm_num [minimal] at hh

theorem two_terms (ha : equation a) (hb : equation b) (hc : equation c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x^2*slope a^3 = 9) (hy : y^2*slope b^3 = 9) :
    1+x+y ≠ 0 := by
  intro he
  obtain ⟨h₁,h₂,_⟩ := symmetric (spectrum ha) (spectrum hb) (spectrum hc)
    (separate ha hb hab) (separate ha hc hac) (separate hb hc hbc)
  rw [← read_amplitude ha hx,← read_amplitude hb hy,eq_neg_of_add_eq_zero_right he] at h₁ h₂
  generalize hw : amplitude c = w at h₁ h₂
  have h₃ := spectrum hc
  rw [hw] at h₃
  unfold minimal at h₃
  have ht : 464-108*w-81*w^2 = 0 := by
    linear_combination 108*h₂-27*(2*x^2+2*x-4+3*w)*h₁
  apply one_ne_zero (α := K)
  linear_combination (45*w-74)*h₃/87568+(405*w^2+9*w+190)*ht/87568

theorem optional (ha : equation a) (hb : equation b) (hc : equation c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x = 0 ∨ x^2*slope a^3 = 9)
    (hy : y = 0 ∨ y^2*slope b^3 = 9)
    (hz : z = 0 ∨ z^2*slope c^3 = 9) :
    1+x+y+z ≠ 0 := by
  rcases hx with rfl|hx <;> rcases hy with rfl|hy <;> rcases hz with rfl|hz <;>
    try simp only [add_zero]
  · exact one_ne_zero
  · exact one_term hc hz
  · exact one_term hb hy
  · exact two_terms hb hc ha hbc hab.symm hac.symm hy hz
  · exact one_term ha hx
  · exact two_terms ha hc hb hac hab hbc.symm hx hz
  · exact two_terms ha hb hc hab hac hbc hx hy
  exact signed ha hb hc hab hac hbc hx hy hz

end J2.TwoFiftyTwo.LevelTwo
