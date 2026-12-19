module

public import J2.ThreeEightyFour.AtlasOrders

/-! # The first surviving term of the cubic identity -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

theorem Pieces.tail_bound [CharZero K] (h : Pieces P Q S U V D z v d) :
    Bound hor (x K^9*(9*V^2-36*U*D)) (-13) := by
  rw [mul_assoc 36,← map_ofNat (C : K →+* Plane K) 9,
    ← map_ofNat (C : K →+* Plane K) 36]
  exact ((bound_x K hor).pow 9).mul (((h.v_order.pow 2).C_mul _).sub
    ((h.u_order.mul h.d_order).C_mul _))

variable [CharZero K]

theorem Pieces.core_bound (h : Pieces P Q S U V D z v d) :
    Bound hor (4*U^3-12*(S^2*D)) (-11) := by
  have hh := h.low.sub (h.tail_bound.mono (by decide))
  rwa [residueFour,add_sub_cancel_right,mul_assoc 12] at hh

theorem Pieces.core_row (h : Pieces P Q S U V D z v d) :
    ∃ l : K, l ≠ 0 ∧ band hor (-11) (4*U^3-12*(S^2*D)) = Polynomial.C l*normTen d := by
  obtain ⟨t,ht,hr⟩ := h.norm.horizontal
  have hh := congrArg (band hor (-38)) h.expansion
  rw [← map_ofNat (C : K →+* Plane K) 4,band_C,
    show band hor (-38) (Q^2-P^3) = _ from hr.row,band_shift h.low 27 (by decide),
    residueFour,map_add,band_lower h.tail_bound (by decide),add_zero,mul_assoc 12] at hh
  exact ⟨4*t,mul_ne_zero (by norm_num) ht,by rw [map_mul,mul_assoc,← hh]⟩

theorem Pieces.lead_cube (h : Pieces P Q S U V D z v d) :
    band hor (-3) U ^ 3 = 3*band hor (-4) S ^ 2 * band hor (-1) D := by
  have hh := band_lower h.core_bound (by decide : (-11:ℤ) < -9)
  rw [map_sub,← map_ofNat (C : K →+* Plane K) 4,← map_ofNat (C : K →+* Plane K) 12,
    band_C,band_C,band_power h.u_order 3 (by decide),
    band_prod (h.s_order.pow 2) h.d_order (by decide),
    band_power h.s_order 2 rfl,map_ofNat,map_ofNat] at hh
  apply mul_left_cancel₀ (by norm_num : (4:K[X]) ≠ 0)
  linear_combination hh

theorem Pieces.lead_square (h : Pieces P Q S U V D z v d) :
    band hor (-3) U ^ 2 = band hor (-4) S * band hor (-2) V := by
  have hh := congrArg (band hor (-6)) h.det
  have ht : Bound hor (x K^9*D) (-10) := ((bound_x _ _).pow 9).mul h.d_order
  rw [map_sub,band_lower ht (by decide),band_power h.u_order 2 (by decide),
    band_prod h.s_order h.v_order (by decide)] at hh
  exact sub_eq_zero.mp hh

theorem Pieces.u_nonzero [IsAlgClosed K] (h : Pieces P Q S U V D z v d) : band hor (-3) U ≠ 0 := by
  intro hz
  have hu : Bound hor U (-4) := band_drop h.u_order (by decide) hz
  have ha : Bound hor (4*U^3) (-12) := by
    rw [← map_ofNat (C : K →+* Plane K)]
    exact (hu.pow 3).C_mul _
  have hb := (ha.mono (by decide : (-12:ℤ) ≤ -11)).sub h.core_bound
  rw [sub_sub_cancel,← map_ofNat (C : K →+* Plane K)] at hb
  have hd : Bound hor D (-3) :=
    strip_factor (h.s_top.pow 2) (unscale (by norm_num : (12:K) ≠ 0) hb) (by decide)
  obtain ⟨t,ht,hr⟩ := h.s_lead
  obtain ⟨l,hl,he⟩ := h.core_row
  rw [map_sub,band_lower ha (by decide),← map_ofNat (C : K →+* Plane K) 12,
    band_C,band_prod (h.s_order.pow 2) hd (by decide),band_power h.s_order 2 rfl,hr,
    map_ofNat,spike,normTen] at he
  have hh : (-12)*Polynomial.C t^2*Polynomial.X^2*band hor (-3) D =
      Polynomial.C l*tailFour d := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 Polynomial.X_ne_zero)
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero d)))
    linear_combination he
  have hv := congrArg (Polynomial.eval 0) hh
  simp [tailFour,hl,h.dn] at hv

end J2.ThreeEightyFour.Atlas
