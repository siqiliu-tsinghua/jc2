module

public import J2.Residue.Polynomial

/-! # Converting the column chart back to a polynomial Keller pair -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {u E F m i j : ℕ} {a b z : K}

theorem Bound.undo_column (h : Bound (mixed u 1) P E) :
    scaleY (Polynomial.X^u) (reindex (mixed u 1) E 1 P) = x K^E*P := by
  rw [P.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have he := h _ hl
  rw [reindex_term,scaleY,map_mul,map_mul,map_pow,map_pow,map_pow,subst_C,subst_x,subst_y,
    along_X,mul_pow,← pow_mul,← mul_assoc (x K^_),← pow_add,monomial_pair]
  rw [wt_mixed] at he ⊢
  have ht : ((E:ℤ)-(u*l 1-(1:ℤ)*l 0)).toNat+u*l 1 = E+l 0 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (by omega),Nat.cast_add]
    omega
  rw [ht,pow_add]
  ring

theorem Bound.undo_center (h : Bound (mixed u 1) P E) (a z : K) :
    scaleY (Polynomial.X^u) (J2.subst (x K) (moveY (Polynomial.C z))
      (C a*centerFace (mixed u 1) E 1 z P)) = x K^E*(C a*P) := by
  rw [map_mul,subst_C,centerFace,subst_subst,subst_x,map_add,subst_y,subst_C,
    moveY,along_C,sub_add_cancel,subst_id,map_mul,h.undo_column,
    show scaleY (Polynomial.X^u) (C a) = C a from subst_C _ _ _]
  ring

theorem Bound.center_y (h : Bound (axis 1) P m) (w : Weight) (r : ℤ) (a z : K) :
    Bound (axis 1) (C a*centerFace w r 1 z P) m :=
  ((reindex_y r h).subst (bound_x _ _) (bound_center (by decide) z)).C_mul a

theorem Bound.center_vertex (h : Bound (mixed u 1) P E) (hp : Bound (axis 1) P m)
    (hm : idx i m ∈ P.support) (ha : a ≠ 0) (z : K) (he : E+i = u*m+j) :
    (slice (C a*centerFace (mixed u 1) E 1 z P) m).coeff j ≠ 0 := by
  have hw : mixed u 1 = dir (-1) u := by
    funext t; fin_cases t <;> simp
  rw [slice_scale,centerFace,show y K+C z = moveY (-Polynomial.C z) by simp [moveY],
    (reindex_y _ hp).slice_moveY,Polynomial.coeff_C_mul,slice_coeff]
  rw [hw] at h ⊢
  have he' : (E:ℤ)+i = u*(m:ℤ)+j := by exact_mod_cast he
  rw [h.dir_entry (i := i) (by decide) (by rw [mul_comm (m:ℤ)]; omega)]
  exact mul_ne_zero ha (mem_support_iff.mp hm)

theorem Keller.column_poly_of_orders [CharZero K] [IsAlgClosed K] (hk : Keller P Q)
    (hp : Bound (mixed u 1) P E) (hq : Bound (mixed u 1) Q F)
    (hh : Bound (axis 1) P m) (hm : 0 < m)
    (ht : (slice (C a*centerFace (mixed u 1) E 1 z P) m).eval 0 = 1)
    (hd : ∀ t : K, t ≠ 0 →
      (slice (C a*centerFace (mixed u 1) E 1 z P) m).rootMultiplicity t < m) :
    ∃ W, Residue.Poly (C a*centerFace (mixed u 1) E 1 z P)
      (C b*centerFace (mixed u 1) F 1 z Q) m W := by
  obtain ⟨J,_,hj⟩ := hk
  exact Residue.Poly.make (hh.center_y _ _ _ _) hm ht hd (Polynomial.C z)
    (hp.undo_center a z) (hq.undo_center b z) (J := a*(b*J))
    (by rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul])

theorem Keller.column_poly [CharZero K] [IsAlgClosed K] (hk : Keller P Q)
    (hp : Bound (mixed u 1) P E) (hq : Bound (mixed u 1) Q F)
    (hh : Bound (axis 1) P m) (hm : 0 < m)
    (ht : (slice (C a*centerFace (mixed u 1) E 1 z P) m).eval 0 = 1)
    (hd : (slice (C a*centerFace (mixed u 1) E 1 z P) m).natDegree < m) :
    ∃ W, Residue.Poly (C a*centerFace (mixed u 1) E 1 z P)
      (C b*centerFace (mixed u 1) F 1 z Q) m W := by
  exact hk.column_poly_of_orders hp hq hh hm ht fun t _ => (order_le_degree _ t).trans_lt hd

open Polynomial in
theorem Bound.center_order (h : Bound (mixed u 1) P E) (hp : Bound (axis 1) P m)
    (ha : a ≠ 0) (z : K) (ht : (slice (MvPolynomial.C a*centerFace (mixed u 1) E 1 z P) m).eval 0 = 1)
    {t : K} (hn : t ≠ 0) :
    (slice (MvPolynomial.C a*centerFace (mixed u 1) E 1 z P) m).rootMultiplicity t =
      (slice P m).rootMultiplicity t := by
  have he := congrArg (fun U => slice U m) (h.undo_center a z)
  rw [slice_scaleY,(hp.center_y _ _ _ _).slice_moveY,← pow_mul,slice_x_pow_mul,
    slice_scale a P] at he
  have hm : slice (MvPolynomial.C a*centerFace (mixed u 1) E 1 z P) m ≠ 0 := by
    intro hz; rw [hz,Polynomial.eval_zero] at ht; exact zero_ne_one ht
  have hh : slice P m ≠ 0 := by
    intro hz
    rw [hz,mul_zero,mul_zero] at he
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hm he
  have hv := congrArg (rootMultiplicity t) he
  have hx := mul_ne_zero (Polynomial.C_ne_zero.mpr ha) hh
  rwa [Residue.X_order hm hn,Residue.X_order hx hn,rootMultiplicity_mul hx,
    rootMultiplicity_C,zero_add] at hv

end J2
