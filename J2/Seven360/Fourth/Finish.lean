module

public import J2.Seven360.Fourth.Two

/-! # A first-degree fifth numerator forces a nonconstant determinant jet -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


open Check
variable [CharZero K] {σ τ : ℕ → K} {e v : K}

theorem slopes (x : Sample M A N H L a (a-b) J d σ)
    (y : Sample M A N H L b (b-a) J e τ) (hab : a ≠ b)
    (hx : Moves M A N H L a (a-b)⁻¹ u w) (hy : Moves M A N H L b (b-a)⁻¹ v z)
    (hd : (derivative (determinant N H L)).eval a = 0)
    (he : (derivative (determinant N H L)).eval b = 0) (hn : N.natDegree ≤ 1)
    (ht : (determinant N H L).eval a = (determinant N H L).eval b) :
    Clock.Slopes (Clock.sample σ) (Clock.sample τ) (M.eval b/M.eval a)
      ((b-a)*(derivative M).eval a/M.eval a) ((b-a)*(derivative M).eval b/M.eval a) (e/d) := by
  have h₀ := x.unit
  have h₁ := x.dn
  refine ⟨?_,?_,left_slope x y hab hx hd hn,right_slope x y hab hy he hn⟩
  · simp only [Clock.sample]
    field_simp
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination x.angular-y.angular
  rw [x.value,y.value] at ht
  field_simp
  linear_combination ht

theorem finish [IsAlgClosed K] (h : Sites 20 P Q f J {a,b} M) (hab : a ≠ b)
    (x : Sample M A N H L a (a-b) J d σ) (y : Sample M A N H L b (b-a) J e τ)
    (hx : Moves M A N H L a (a-b)⁻¹ u w) (hy : Moves M A N H L b (b-a)⁻¹ v z)
    (hd : (derivative (determinant N H L)).eval a = 0)
    (he : (derivative (determinant N H L)).eval b = 0) (hn : N.natDegree ≤ 1)
    (ht : (determinant N H L).eval a = (determinant N H L).eval b) : False := by
  have hs := slopes x y hab hx hy hd he hn ht
  have hc : ({a,b} : Finset K).card = 2 := by simp [hab]
  have hm := h.width
  obtain ⟨G,hg,hG⟩ := h.reduced (by omega)
  have ha := sub_ne_zero.mpr hab.symm
  have h₀ := inv_ne_zero (pow_ne_zero 6 ha)
  have hd : M.natDegree = 6 := by omega
  have hv := adjusted_monic (b := a) ha h.top hd
  apply Clock.defeat hv ((change_degree ha h₀ a M).trans hd)
    ((change_degree ha (pow_ne_zero 7 ha) a G).trans (by omega)) (scaled_clock hab hG)
    x.frame x.same y.frame y.same (t := e/d)
  have h₁ : (b-a)*0+a = a := by ring
  have h₂ : (b-a)*1+a = b := by ring
  rw [change_value h₁,change_value h₂,change_first h₁,change_first h₂,
    mul_div_mul_left _ _ h₀,mul_comm (b-a),mul_assoc,mul_div_mul_left _ _ h₀,
    mul_assoc,mul_div_mul_left _ _ h₀]
  exact hs

end Fourth

end J2.Seven360
