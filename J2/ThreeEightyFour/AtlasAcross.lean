module

public import J2.ThreeEightyFour.AtlasAligned

/-! # Orders in the second direction of the triple branch -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

abbrev slant := inward 2 1

theorem slant_zero (h : Bound hor P A) (hz : (band hor A P).coeff 0 = 0) :
    Bound slant P (A-1) := by
  intro m hm
  have hh := h m hm
  by_contra! hu
  rw [wt_inward] at hu hh
  have he : wt hor m = A := by rw [wt_inward]; omega
  have hl : m 1 = 0 := by omega
  have hx := profile_coeff (homogeneous_face hor A P) (by decide : (1:Fin 2) ≠ 0)
    (by decide) he
  change (band hor A P).coeff (m 1) = _ at hx
  simp only [coeff_face,he,↓reduceIte,hl,hz] at hx
  exact mem_support_iff.mp hm hx.symm

variable [CharZero K] [IsAlgClosed K]

theorem Pieces.u_partial (h : Pieces P Q S U V D z v d) : Bound slant U (-4) := by
  obtain ⟨e,_,hh⟩ := h.front_ratio
  obtain ⟨t,_,hs⟩ := h.s_lead
  rw [hs,spike] at hh
  have he : band hor (-3) U = Polynomial.C e*Polynomial.C t*Polynomial.X^2*
      (Polynomial.X-Polynomial.C d) := by
    apply mul_left_cancel₀ Polynomial.X_ne_zero
    rw [hh]
    ring
  apply slant_zero h.u_order
  rw [he,Polynomial.coeff_zero_eq_eval_zero]
  simp

theorem Pieces.s_slant (h : Pieces P Q S U V D z v d) : Bound slant S (-7) := by
  have ht : Bound slant (2*(x K^9*U)) (-13) := by
    rw [← map_ofNat (C : K →+* Plane K)]
    exact (((bound_x K slant).pow 9).mul h.u_partial).C_mul _
  have hh := (h.first.across.mono (by decide : _ ≤ (-13:ℤ))).sub ht
  rw [h.left,add_sub_cancel_right] at hh
  exact bound_power hh (by decide) (by decide)

theorem Pieces.u_slant (h : Pieces P Q S U V D z v d) : Bound slant U (-5) := by
  have hh := h.first.across.sub (h.s_slant.pow 2)
  rw [h.left,add_sub_cancel_left,← map_ofNat (C : K →+* Plane K)] at hh
  exact strip_x (unscale (by norm_num : (2:K) ≠ 0) hh) (by decide)

theorem Pieces.v_slant (h : Pieces P Q S U V D z v d) : Bound slant V (-3) := by
  have ht : Bound slant (baseThree S U) (-21) := by
    rw [baseThree,← map_ofNat (C : K →+* Plane K)]
    exact (h.s_slant.pow 3).add
      ((((bound_x K slant).pow 9).mul (h.s_slant.mul h.u_slant)).C_mul _)
  have hh := (h.second.across.C_mul (2:K)).sub (ht.C_mul (2:K))
  rw [map_ofNat,h.right,add_sub_cancel_left,← map_ofNat (C : K →+* Plane K)] at hh
  exact strip_x (unscale (by norm_num : (3:K) ≠ 0) hh) (by decide)

omit [IsAlgClosed K] in
theorem Pieces.d_slant (h : Pieces P Q S U V D z v d) : Bound slant D (-1) := by
  intro m hm
  have hl := h.d_order m hm
  rw [wt_inward] at hl ⊢
  omega

end J2.ThreeEightyFour.Atlas
