module

public import J2.Seventeen.Units

/-! # Nonvanishing of mixed sums with both coefficients nonzero mod seven -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K : Type*} [Field K] [CharP K 7] {f g l A B : Polynomial K}
variable [IsAlgClosed K] {T R : K[X]} {a b : K}

variable {s : K[X]}

def NoMixedZero (s : K[X]) : Prop :=
  ∀ i j : ℤ, (i:K) ≠ 0 → (j:K) ≠ 0 →
    i*s.coeff 6*s.coeff 8+j*(s.coeff 7)^2 ≠ 0

omit [IsAlgClosed K] in
theorem nonsquare {i j : ℤ} (hi : (i:K) ≠ 0) :
    (j:K)^2 ≠ 5*(i:K)^2 := by
  intro e
  have h (v : ℤ) : (v:K)^7 = v := (map_intCast (frobenius K 7) v)
  have hj := h j
  have ht := h i
  have hv := pow_ne_zero 2 hi
  clear * - e hj ht hv
  grind

theorem Quartics.noMixedZero (q : Quartics f g l A B)
    (h0 : s.coeff 0 = 1) (h : Agree 9 (s^2) f) : NoMixedZero s := by
  have hm := q.units h0 h
  intro i j hi hj e
  have h₇ : s.coeff 7 ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,mul_assoc] at e
    apply hm.hankel
    rw [hz,zero_pow (by decide : 2 ≠ 0)]
    exact (mul_eq_zero.mp e).resolve_left hi
  have h₈ : s.coeff 8 ≠ 0 := by
    intro hz
    rw [hz,mul_zero,zero_add] at e
    exact mul_ne_zero hj (pow_ne_zero _ h₇) e
  obtain ⟨T,a,t⟩ := q.split
  by_cases ha : a = 0
  · subst a
    obtain ⟨x,y,_,rfl,_⟩ := square_normal q t
    exact h₇ (square_rows h0 h).2.1
  obtain ⟨b,rfl,hb⟩ := triple_normal q t ha
  obtain ⟨e₆,e₇,e₈⟩ := triple_rows h0 h
  rcases hb with rfl|hb
  · exact h₈ (by simp [e₈])
  have h₆ : s.coeff 6 = 2*a^5*(a+b) := by rw [e₆]; clear * - hb; grind
  have hk : s.coeff 7 = -a*s.coeff 6 := by rw [e₇,h₆]; clear * - hb; grind
  have hl : s.coeff 8 = a*b*s.coeff 6 := by rw [e₈,h₆]; clear * - hb; grind
  rw [hl,hk] at e
  have he : i*b+j*a = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero ha (pow_ne_zero 2 hm.sixth))
    linear_combination e
  apply nonsquare (j := j) hi
  apply mul_right_cancel₀ (pow_ne_zero 2 ha)
  linear_combination (j*a-i*b)*he + (i:K)^2*hb

end J2.Seventeen
