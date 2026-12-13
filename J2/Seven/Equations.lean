module

public import J2.Seven.Moments

/-!
# Coefficients of T² − SL

Write H,p,m,r,s for the coefficients of S and a,b,l for the three
following coefficients of the lifted root. The cubic T has one
remaining coefficient d. The parameter z records the fourth resonance.
-/

@[expose] public section
noncomputable section
namespace J2.Seven

section
variable {R : Type*} [CommRing R]

def t₁ (H p a b : R) := p*a+H*b
def t₂ (H p m a b l : R) := m*a+p*b+H*l
def l₁ (H p a b : R) := p*a^2+2*H*a*b
def l₂ (H p m a b l : R) := m*a^2+2*p*a*b+H*(b^2+2*a*l)
def moment (H p m a b l : R) := m*a^2+3*p*a*b+3*H*(a*l+b^2)

structure Equations (H p m r s a b l d z q : R) : Prop where
  third : 2*(H*a)*d + 2*t₁ H p a b*t₂ H p m a b l =
    p*l₂ H p m a b l + m*l₁ H p a b + r*(H*a^2)
  fourth : 2*t₁ H p a b*d + t₂ H p m a b l^2 =
    m*l₂ H p m a b l + r*l₁ H p a b + s*(H*a^2)
  fifth : 3*(2*t₂ H p m a b l*d - r*l₂ H p m a b l - s*l₁ H p a b) = H*a^3
  sixth : 3*(d^2-s*l₂ H p m a b l) = p*a^3+3*H*a^2*b-z
  seventh : q = a*moment H p m a b l

end

variable {K : Type*} [Field K] {S T L W : Plane K} {α c : K} {q : Polynomial K}

theorem Shape.coeffs (h : Shape S T L W α) :
    border T = lin α*border W ∧
    coeffX T 1 = t₁ (lin α) (coeffX S 1) (border W) (coeffX W 1) ∧
    coeffX T 2 = t₂ (lin α) (coeffX S 1) (coeffX S 2) (border W) (coeffX W 1) (coeffX W 2) ∧
    border L = lin α*border W^2 ∧
    coeffX L 1 = l₁ (lin α) (coeffX S 1) (border W) (coeffX W 1) ∧
    coeffX L 2 = l₂ (lin α) (coeffX S 1) (coeffX S 2) (border W) (coeffX W 1) (coeffX W 2) := by
  have h₀ := coeffX_eq h.mid (by decide : 0 < 3)
  have h₁ := coeffX_eq h.mid (by decide : 1 < 3)
  have h₂ := coeffX_eq h.mid (by decide : 2 < 3)
  have g₀ := (coeffX_eq h.last (by decide : 0 < 3)).symm
  have g₁ := (coeffX_eq h.last (by decide : 1 < 3)).symm
  have g₂ := (coeffX_eq h.last (by decide : 2 < 3)).symm
  simp only [coeffX_zero,map_mul,map_pow,h.first] at h₀ g₀
  norm_num [pow_two,coeffX_mul,Finset.sum_range_succ,h.first] at h₁ h₂ g₁ g₂
  refine ⟨h₀,?_,?_,g₀,?_,?_⟩
  · rw [h₁,t₁]; ring
  · rw [h₂,t₂]; ring
  · rw [g₁,l₁]; ring
  · rw [g₂,l₂]; ring

theorem Shape.equations [CharZero K] (h : Shape S T L W α) (he : Moments S T L W c q) :
    Equations (lin α) (coeffX S 1) (coeffX S 2) (coeffX S 3) (coeffX S 4)
      (border W) (coeffX W 1) (coeffX W 2) (coeffX T 3) (Polynomial.C c*Polynomial.X^4) q := by
  obtain ⟨h₀,h₁,h₂,g₀,g₁,g₂⟩ := h.coeffs
  have e₃ := (mul_eq_zero.mp (he.lower (by decide : 3 < 5))).resolve_left (by norm_num)
  have e₄ := (mul_eq_zero.mp (he.lower (by decide : 4 < 5))).resolve_left (by norm_num)
  have e₅ := he.upper (by decide : 0 < 3)
  have e₆ := he.upper (by decide : 1 < 3)
  have e₇ := he.upper (by decide : 2 < 3)
  rw [tail_zero,h.first] at e₅
  rw [tail_one,h.first] at e₆
  have hr : Bound (axis 0) (err S T L) 6 := (h.ht.pow 2).sub (h.hs.mul h.hl)
  rw [hr.coeffX_zero (by decide),mul_zero,tail_two,h.first] at e₇
  norm_num [err,pow_two,coeffX_sub,coeffX_mul,Finset.sum_range_succ,h.first,
    h₀,h₁,h₂,g₀,g₁,g₂] at e₃ e₄ e₅ e₆
  simp (disch := decide) [h.hs.coeffX_zero,h.ht.coeffX_zero,h.hl.coeffX_zero] at e₃ e₄ e₅ e₆
  constructor
  · linear_combination e₃
  · linear_combination e₄
  · linear_combination e₅
  · linear_combination e₆
  · unfold moment
    linear_combination e₇

end J2.Seven
