module

public import J2.Double.Small

/-! # Reading the reduced equation one row at a time -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Double

variable {K : Type*} [Field K] {S T L : Plane K} {d m γ i j t : ℕ}
  {G : Polynomial K} {J : K}

namespace Small

variable (h : Small d m γ i j t S T L G J)
include h

theorem s_top : slice S m = 1 := h.monic.top

theorem s_high {n : ℕ} (hn : m < n) : slice S n = 0 := h.monic.bound.slice_zero (by omega)

theorem t_high {n : ℕ} (hn : m ≤ n) : slice T n = 0 := h.ht.slice_zero (by omega)

theorem l_high {n : ℕ} (hn : m ≤ n+1) : slice L n = 0 := h.hl.slice_zero (by omega)

theorem r_high {n : ℕ} (hn : m ≤ n) : slice (T^2-S*L) n = 0 := h.hr.slice_zero (by omega)

theorem t_zero (n : ℕ) : (slice T n).eval 0 = 0 := by
  rw [slice_border,h.border_zero,Polynomial.coeff_zero]

theorem row (n : ℕ) :
    Polynomial.C J * (Polynomial.X^i*slice (moveY G^j) n) =
      Polynomial.C (3:K)*(slice (localJac (2*d) (3*d) T L) n -
        slice (localJac d (4*d) S (T^2-S*L)) n) := by
  have he := congrArg (fun P => slice P n) h.equation
  have hx : x K^i = along (Polynomial.X^i) := by simp
  rw [slice_scale,slice_scale,slice_sub,hx,slice_along_mul] at he
  exact he

theorem s_border (h₀ : ∀ n : ℕ, n < m → (slice S n).eval 0 = 0) :
    border S = Polynomial.X^m := by
  ext n
  rw [← slice_border,Polynomial.coeff_X_pow]
  rcases lt_trichotomy n m with hl|rfl|hg
  · rw [h₀ n hl,ite_eq_right (by omega)]
  · rw [h.s_top,Polynomial.eval_one,ite_eq_left rfl]
  · rw [h.s_high hg,Polynomial.eval_zero,ite_eq_right (by omega)]

theorem split (ht : 0 < t) (hlt : t < m) : border S ≠ Polynomial.X^m := by
  intro he
  obtain ⟨z,hz⟩ := h.marked
  rw [he,order_pow Polynomial.X_ne_zero] at hz
  have hn : 0 < (Polynomial.X : Polynomial K).rootMultiplicity z := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hz
    omega
  have := Nat.le_mul_of_pos_right m hn
  omega

end Small
end J2.Double
