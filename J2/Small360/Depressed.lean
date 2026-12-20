module

public import J2.Small360.Sextic

/-! # Reducing a terminal triple with integral slope to the even case -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {A B R : K[X]} {u L : K} {b : ℕ}

theorem parity (h : EndForm 2 3 3 b A B u L) (hn : L ≠ 0) (hp : A.coeff 5 = 0) :
    EndForm 2 3 3 2 A B u L := by
  have ha : A.natDegree = 6 := h.da
  have hb : B.natDegree = 9 := h.db
  have ha' := ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)
  have hb' := ne_zero_of_natDegree_gt (by omega : 0 < B.natDegree)
  have he : 2*A*derivative B-3*derivative A*B = C L := by simpa using h.eqn
  let x := A.leadingCoeff⁻¹
  let y := B.leadingCoeff⁻¹
  have hx : x ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr ha')
  have hy : y ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hb')
  have hh := even_rows (A := A*C x) (B := B*C y)
    (by rw [natDegree_mul_C hx,ha]) (by rw [natDegree_mul_C hy,hb])
    (by rw [coeff_mul_C,← ha,coeff_natDegree]; exact mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr ha'))
    (by rw [coeff_mul_C,← hb,coeff_natDegree]; exact mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hb'))
    (by rw [coeff_mul_C,hp,zero_mul]) (mul_ne_zero (mul_ne_zero hn hx) hy) (by
      rw [derivative_mul,derivative_mul,derivative_C,derivative_C,map_mul,map_mul]
      linear_combination C x*C y*he)
  simp only [coeff_mul_C,mul_eq_zero,hx,hy,or_false] at hh
  obtain ⟨h₃,h₁,h₀,h₂,h₄,h₆,h₈⟩ := hh
  refine ⟨h.da,h.db,h.leadA,h.leadB,?_,?_,h.eqn⟩
  · intro j hj hw
    rcases (show j = 1 ∨ j = 3 ∨ j = 5 by omega) with rfl|rfl|rfl <;> assumption
  · intro j hj hw
    rcases (show j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> assumption

omit [CharZero K] in
theorem terminal {v k : ℕ} (hv : v = 1 ∨ v = 2 ∨ v = 3) (hk : k = 2 ∨ k = 3) :
    Sieve.children 2 3 (5*v) (4*v) k (Sieve.survives 2 3 k) = false := by
  rcases hv with rfl|rfl|rfl <;> rcases hk with rfl|rfl <;> decide +kernel

end J2.Small360
