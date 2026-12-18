module

public import J2.Eight351.Conic

/-! # Interchanging the two equal labels and recovering the other clock values -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Cert
open Eightfold.Mother TripleClock

variable {K : Type*} [Field K] {σ : ℕ → K}
  {M R F G : K[X]} {z w d : K} {m n j k : ℕ}


variable [CharP K 19] {i l r s v t y u a : K}

omit [CharP K 19] in
theorem flipped (h : Ratios z w (-(j:K)^2) r s M) :
    Ratios w z (-(j:K)^2) r⁻¹ (s/r) M := by
  have hr := h.rn
  constructor
  · field_simp
    linear_combination h.square
  · rw [h.pair]
    field_simp
  · rw [h.third,h.pair]
    field_simp
    ring
  · field_simp
    linear_combination h.conic
  · field_simp
    simpa [add_comm,hr] using h.unit
  · exact inv_ne_zero hr
  exact div_ne_zero h.sn hr

theorem flip_den (h : Ratios z w (-(j:K)^2) r s M) (hj : (j:K) ≠ 0)
    (hd : 1-r-6*(s/j) = 0) : 1-r⁻¹-6*(s/r/j) ≠ 0 := by
  have hr := h.rn
  have h₀ : (19:K) = 0 := nineteen
  intro he
  have ha : r-1-6*(s/j) = 0 := by
    field_simp at he ⊢
    linear_combination he
  apply mul_ne_zero (show (12:K) ≠ 0 by grind) (div_ne_zero h.sn hj)
  linear_combination -hd-ha

omit [CharP K 19] in
theorem on_conic (h : Ratios z w (-(j:K)^2) r s M) (hj : (j:K) ≠ 0) :
    (s/(j:K))^2 = -(1+r^2) := by
  field_simp
  linear_combination h.conic

theorem others (he : clockOp (cubic z w) M R = C d) (hn : Regular z w M)
    (h : Ratios z w (-(j:K)^2) r s M) :
    r*R.eval z = R.eval w ∧ s*R.eval 0 = -R.eval w := by
  have hz := congrArg (eval z) he
  have hw := congrArg (eval w) he
  have hu := congrArg (eval 0) he
  simp [clockOp,cubic,derivative_mul] at hz hw hu
  rw [h.pair] at hz
  rw [h.third] at hu
  have h₀ : (19:K) = 0 := nineteen
  have hp : (13:K) ≠ 0 := by grind
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hn.wn) hn.zw) hn.wz)
    linear_combination hw - hz + 13*r*(z-w)*M.eval w*R.eval z*h.square
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hn.wn) hn.zw) hn.wz)
  linear_combination hu - hw - 13*w*s*M.eval w*R.eval 0*h.square

end Cert

end J2.Eight351
