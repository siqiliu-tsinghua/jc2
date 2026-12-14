module

public import J2.Seventeen.TripleRows
public import J2.Seventeen.SquareRows

/-! # Unit tests for the two Hankel factors and the second moment -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K : Type*} [Field K] [CharP K 7] {f g l A B s : Polynomial K} {a b : K}

structure Units (s : K[X]) : Prop where
  sixth : s.coeff 6 ≠ 0
  hankel : s.coeff 6*s.coeff 8 ≠ (s.coeff 7)^2
  moment : 2*s.coeff 6*s.coeff 8 ≠ 5*(s.coeff 7)^2

theorem square_units (hb : b ≠ 0) (h0 : s.coeff 0 = 1)
    (h : Agree 9 (s^2) (cubeBase a b^3)) : Units s := by
  obtain ⟨e₆,e₇,e₈⟩ := square_rows h0 h
  have hn := pow_ne_zero 7 hb
  have hh := pow_ne_zero 3 hb
  clear * - hn hh e₆ e₇ e₈
  constructor <;> grind

theorem triple_units (ha : a ≠ 0) (hb : b = 0 ∨ b^2 = 5*a^2)
    (h0 : s.coeff 0 = 1) (h : Agree 9 (s^2) (tripleBase a b)) : Units s := by
  obtain ⟨e₆,e₇,e₈⟩ := triple_rows h0 h
  rcases hb with rfl|hb
  · have hn : s.coeff 7 ≠ 0 := by
      rw [e₇,zero_pow (by decide : 7 ≠ 0),mul_zero,add_zero]
      exact mul_ne_zero (neg_ne_zero.mpr (natCast_nonzero
        (by decide : 0 < 2) (by decide : 2 < 7))) (pow_ne_zero _ ha)
    have hz : s.coeff 8 = 0 := by simp [e₈]
    exact ⟨by simpa [e₆] using pow_ne_zero 6 ha,
      by rw [hz,mul_zero]; exact (pow_ne_zero _ hn).symm,
      by rw [hz,mul_zero]; exact (mul_ne_zero (natCast_nonzero
        (by decide : 0 < 5) (by decide : 5 < 7)) (pow_ne_zero _ hn)).symm⟩
  have hm : a+b ≠ 0 ∧ b ≠ a ∧ 2*b ≠ 5*a := by clear * - ha hb; grind
  have h₆ : s.coeff 6 = 2*a^5*(a+b) := by rw [e₆]; clear * - hb; grind
  have h₇ : s.coeff 7 = -a*s.coeff 6 := by rw [e₇,h₆]; clear * - hb; grind
  have h₈ : s.coeff 8 = a*b*s.coeff 6 := by rw [e₈,h₆]; clear * - hb; grind
  have hn : s.coeff 6 ≠ 0 := by
    rw [h₆]
    exact mul_ne_zero (mul_ne_zero (natCast_nonzero
      (by decide : 0 < 2) (by decide : 2 < 7)) (pow_ne_zero _ ha)) hm.1
  refine ⟨hn,?_,?_⟩
  · rw [h₈,h₇]
    intro e
    apply mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr hm.2.1)) (pow_ne_zero 2 hn)
    linear_combination e
  rw [h₈,h₇]
  intro e
  apply mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr hm.2.2)) (pow_ne_zero 2 hn)
  linear_combination e

theorem Quartics.units [IsAlgClosed K] (q : Quartics f g l A B)
    (h0 : s.coeff 0 = 1) (h : Agree 9 (s^2) f) : Units s := by
  obtain ⟨T,a,t⟩ := q.split
  by_cases ha : a = 0
  · subst a
    obtain ⟨x,y,hy,rfl,_⟩ := square_normal q t
    exact square_units hy h0 h
  obtain ⟨b,rfl,hb⟩ := triple_normal q t ha
  exact triple_units ha hb h0 h

end J2.Seventeen
