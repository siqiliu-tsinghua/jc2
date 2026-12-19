module

public import J2.ThreeEightyFour.AtlasBend

/-! # Bounds at both ends of the second reduction -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

variable [CharZero K]

theorem Bend.y_size (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) : Bound (dir 1 1) Y 4 := by
  have ht := h.n_size.add ((line_bound z v κ ρ).mul h.f_size)
  rw [← u.middle,← pow_one (x K)] at ht
  exact strip_x ht (by decide)

theorem Bend.v_size (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) : Bound (dir 1 1) V 4 := by
  have hl := line_bound z v κ ρ
  have hn := hl.mul h.n_size
  have ht := (h.data.m_size.add (hn.add hn)).add ((hl.pow 2).mul h.f_size)
  rw [← two_mul,← u.bottom] at ht
  exact strip_x ht (by decide)

variable [IsAlgClosed K]

theorem Reduced.f_top (h : Reduced P Q S I M D N F z v d e) (hk : Crown N F z v κ) : Top hor F (-2) := by
  refine ⟨h.f_order,fun hz => ?_⟩
  have hh := h.f_row hk
  change col (face hor (-2) F) = _ at hh
  rw [hz,map_zero] at hh
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ hk.kn) (pow_ne_zero _ h.data.raw.zn))) (ray_pair_ne _) hh.symm

theorem Bend.y_order (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) : Bound hor Y (-2) := by
  have hl := total_vanish (lineAt z v κ ρ)
  have ht : Bound hor (N+lineAt z v κ ρ*F) (-2) := h.n_order.add (hl.mul h.f_order)
  have hh : Bound hor (N+lineAt z v κ ρ*F) (-3) := by
    apply band_drop ht (by decide)
    rw [map_add,band_prod hl h.f_order (by decide),line_constant,h.n_row u.head,
      h.f_row u.head,← mul_assoc,← map_mul,← add_mul,← map_add,
      show κ*z^2*(z-v)+ -κ⁻¹*(z-v)*(κ^2*z^2) = 0 by field_simp [u.head.kn]; ring,
      map_zero,zero_mul]
  rw [← u.middle,← pow_one (x K)] at hh
  exact strip_x hh (by decide)

theorem Bend.v_order (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) : Bound hor V (-2) := by
  have ht := ((u.y_order h).pow 2).sub (((bound_x K hor).pow 3).mul h.data.d_order)
  rw [← u.det h,sub_sub_cancel] at ht
  exact strip_factor (h.f_top u.head) ht (by decide)

end J2.ThreeEightyFour.Atlas
