module

public import J2.Residue.Half
public import J2.Residue.Column

/-! # Polynomial residues of switched powers at a partial crossing -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q T U V : Plane K} {α β z : K} {G : Polynomial K}
    {p r s A b E F u : ℕ}

theorem Horizontal.switched_poly [CharZero K] [IsAlgClosed K]
    (h : Horizontal P Q T r s A b) (hs : ∀ t : K, t ≠ 0 → 2*(row T).rootMultiplicity t < b)
    (hp : 0 < p) (hu : Bound (axis 1) U (↑(s*b:ℕ))) (ht : (slice U (s*b)).eval 0 = 1)
    (hU : scaleY (X^u) (subst (x K) (moveY G) U) = x K^E*(MvPolynomial.C β*Q))
    (hV : scaleY (X^u) (subst (x K) (moveY G) V) = x K^F*(MvPolynomial.C α*P)) :
    ∃ W, Poly U (V^p) (s*b) W := by
  have hm := Nat.mul_pos h.data.right_pos h.pos
  obtain ⟨d,hq⟩ := bound_exists (V^p) (axis 1)
  obtain ⟨n,R,hr⟩ := fraction hu hm hq
  let L := (slice U (s*b))^n
  have hL : L.eval 0 ≠ 0 := by simp [L,ht]
  have hv : scaleY (X^u) (subst (x K) (moveY G) (V^p)) =
      x K^(F*p)*(MvPolynomial.C α*P)^p := by
    rw [map_pow,map_pow,hV,mul_pow,pow_mul]
  have hw := (hr.move G).scale hU hv
  let S := scaleY (X^u) (subst (x K) (moveY G) R)
  have he : Fraction Q ((MvPolynomial.C α)^p*P^p) (s*b) (L*X^(F*p)) S := by
    obtain ⟨D,hd⟩ := hw.data
    refine ⟨hw.low,MvPolynomial.C β*D,?_⟩
    rw [← mul_pow]
    exact hd.trans (by ring)
  obtain ⟨k,hk⟩ := h.only_weight hs he
    (mul_ne_zero (fun hz => hL (by rw [hz,eval_zero])) (pow_ne_zero _ X_ne_zero))
    (by rw [← map_pow]; exact (bound_C _ _).mono (by decide)) hp
  have hR : Bound (axis 1) R (↑(s*b-1:ℕ)) := by rw [Nat.cast_sub hm,Nat.cast_one]; exact hr.low
  have he' := congrArg (fun H => slice H (s*b)) hU
  rw [slice_scaleY,hu.slice_moveY,slice_x_pow_mul,slice_scale] at he'
  dsimp only [S] at hk
  rw [slice_scaleY,hR.slice_moveY] at hk
  have h₀ : IsCoprime X (L*slice U (s*b)) := by
    simpa using coprime_linear (show (L*slice U (s*b)).eval 0 ≠ 0 by simpa [ht])
  have hv' : L*slice U (s*b) ∣ slice R (s*b-1) := by
    have h₁ : L*slice U (s*b) ∣ X^E*C β*(L*X^(F*p)*slice Q (s*b)) := by
      refine ⟨(X^u)^(s*b)*X^(F*p),?_⟩
      linear_combination -L*X^(F*p)*he'
    have h₂ := h₁.trans (mul_dvd_mul (dvd_refl _) hk)
    apply h₀.symm.pow_right.dvd_of_dvd_mul_left
      (y := X^(E+u*(s*b-1)+k))
    -- The scalar β is a unit by the normalization at the top row.
    have hβ : β ≠ 0 := by
      rintro rfl
      rw [map_zero,zero_mul,mul_zero] at he'
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))
        (fun he => by rw [he,eval_zero] at ht; exact zero_ne_one ht) he'
    refine h₂.trans ⟨C β⁻¹,?_⟩
    have h₃ : C β*C β⁻¹ = (1 : K[X]) := by rw [← map_mul,mul_inv_cancel₀ hβ,map_one]
    rw [pow_add,pow_add,pow_mul]
    linear_combination -X^E*(X^u)^(s*b-1)*X^k*slice R (s*b-1)*h₃
  obtain ⟨W,hW⟩ := hv'
  exact ⟨W,hu,ht,L,R,hL,hr,hW⟩

end J2
