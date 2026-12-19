module

public import J2.ThreeEightyFour.AtlasBand

/-! # Horizontal orders four, three, two, one -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

theorem pad_left (U : Plane K) : Bound hor (2*(x K^9*U)) (-9) := by
  rw [← map_ofNat (C : K →+* Plane K)]
  exact (((bound_x K hor).pow 9).mul (total_vanish _)).C_mul _

theorem Pieces.s_order (h : Pieces P Q S U V D z v d) : Bound hor S (-4) := by
  have hh : Bound hor (P-2*(x K^9*U)) (-8) := h.first.along.sub ((pad_left U).mono (by decide))
  rw [h.left,add_sub_cancel_right] at hh
  exact bound_power hh (by decide) (by decide)

theorem Pieces.s_top (h : Pieces P Q S U V D z v d) : Top hor S (-4) := by
  refine ⟨h.s_order,fun hz => ?_⟩
  obtain ⟨e,he,ht⟩ := h.first.spike_row
  have hh : Bound hor P (-9) := by
    rw [h.left]
    exact (((h.s_order.drop hz).pow 2).mono (by decide)).add (pad_left U)
  exact absurd (ht.top.le hh) (by decide)

theorem Pieces.s_lead [IsAlgClosed K] (h : Pieces P Q S U V D z v d) :
    ∃ t : K, t ≠ 0 ∧ band hor (-4) S = Polynomial.C t*spike d := by
  obtain ⟨e,he,ht⟩ := h.first.spike_row
  have hh : band hor (-8) P = Polynomial.C e*spike d^2 := ht.row
  rw [h.left,map_add,band_lower (pad_left U) (by decide),add_zero,
    band_power h.s_order 2 (by decide)] at hh
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq e (by decide : 0 < 2)
  have hn : t ≠ 0 := fun hz => he (by rw [← ht,hz]; simp)
  rw [← ht,map_pow,← mul_pow] at hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h₁|h₂
  · exact ⟨t,hn,h₁⟩
  · exact ⟨-t,neg_ne_zero.mpr hn,by rw [map_neg,neg_mul,h₂]⟩

theorem Pieces.cubic_bound (h : Pieces P Q S U V D z v d) :
    Bound hor (4*U^3-12*(S^2*D)) (-9) := by
  have hh := (h.low.mono (by decide : (-11:ℤ) ≤ -9)).sub
    (show Bound hor (x K^9*(9*V^2-36*U*D)) (-9) from
      ((bound_x K hor).pow 9).mul (total_vanish _))
  rwa [residueFour,add_sub_cancel_right,mul_assoc 12] at hh

variable [CharZero K]

theorem Pieces.u_order (h : Pieces P Q S U V D z v d) : Bound hor U (-3) := by
  have ht : Bound hor (12*(S^2*D)) (-8) := by
    rw [← map_ofNat (C : K →+* Plane K)]
    exact ((h.s_order.pow 2).mul (total_vanish D)).C_mul _
  have hh := (h.cubic_bound.mono (by decide : (-9:ℤ) ≤ -8)).add ht
  rw [sub_add_cancel,← map_ofNat (C : K →+* Plane K)] at hh
  exact bound_power (unscale (by norm_num : (4:K) ≠ 0) hh) (by decide) (by decide)

theorem Pieces.v_order (h : Pieces P Q S U V D z v d) : Bound hor V (-2) := by
  have ht : Bound hor (x K^9*D) (-9) := ((bound_x _ _).pow 9).mul (total_vanish _)
  have hh := (h.u_order.pow 2).sub (ht.mono (by decide))
  rw [← h.det,sub_sub_cancel] at hh
  exact strip_factor h.s_top hh (by decide)

theorem Pieces.d_order (h : Pieces P Q S U V D z v d) : Bound hor D (-1) := by
  have hh := (h.u_order.pow 3).C_mul (4:K)
  rw [map_ofNat] at hh
  have he := hh.sub h.cubic_bound
  rw [sub_sub_cancel,← map_ofNat (C : K →+* Plane K)] at he
  exact strip_factor (h.s_top.pow 2) (unscale (by norm_num : (12:K) ≠ 0) he) (by decide)

end J2.ThreeEightyFour.Atlas
