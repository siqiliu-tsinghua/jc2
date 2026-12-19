module

public import J2.ThreeEightyFour.AtlasReversePair

/-! # Reverse the two reductions and the determinant -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

def slopeLine (z v κ ρ : K) :=
  C (-κ⁻¹)*(y K+C (z-v)*x K)+C ρ

theorem flip_line (z v κ ρ : K) : flip 1 (lineAt z v κ ρ) = slopeLine z v κ ρ := by
  rw [lineAt,flip_add,flip_scale,flip_scale,flip_add,flip_y,flip_x,mul_one,slopeLine]
  rw [flip,reindex_C]; norm_num

variable [CharZero K]

theorem Bend.reverse_n (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) :
    flip 5 N = flip 4 Y-slopeLine z v κ ρ*flip 4 F := by
  have hh := congrArg (flip 5) u.middle
  rw [flip_product (tx K).bound (u.y_size h) (by decide),flip_x,one_mul,
    flip_add,flip_product (line_bound _ _ _ _) h.f_size (by decide),flip_line] at hh
  exact eq_sub_of_add_eq hh.symm

theorem Bend.reverse_m (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) :
    flip 6 M = flip 4 V-2*(slopeLine z v κ ρ*flip 4 Y)+slopeLine z v κ ρ^2*flip 4 F := by
  have hh := congrArg (flip 6) u.bottom
  have hl := line_bound z v κ ρ
  rw [flip_shift (u.v_size h) 2 (by decide),flip_add,flip_add,flip_double,
    flip_product hl h.n_size (by decide),flip_product (hl.pow 2) h.f_size (by decide),
    flip_pow hl 2 rfl,flip_line,u.reverse_n h] at hh
  linear_combination -hh

theorem Bend.reverse_d (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) :
    flip 4 Y^2-flip 4 F*flip 4 V = flip 5 D := by
  have hh := congrArg (flip 8) (u.det h)
  rw [flip_sub,flip_pow (u.y_size h) 2 (by decide),
    flip_product h.f_size (u.v_size h) (by decide),flip_shift h.data.d_size 3 (by decide)] at hh
  exact hh

theorem Reduced.reverse_i (h : Reduced P Q S I M D N F z v d e) :
    flip 7 I = flip 5 N+y K*flip 6 M := by
  rw [h.recover_i,flip_add,flip_shift h.n_size 2 (by decide),
    flip_product (show Bound (dir 1 1) (y K) 1 from bound_y K _) h.data.m_size (by decide),flip_y]

theorem Reduced.reverse_s (h : Reduced P Q S I M D N F z v d e) :
    flip 8 S = flip 4 F+2*y K*flip 5 N+y K^2*flip 6 M := by
  have hh := congrArg (flip 8) h.four
  have hy : Bound (dir 1 1) (y K) 1 := bound_y K _
  rw [flip_shift h.f_size 4 (by decide),flip_add,flip_sub,flip_double,
    flip_product hy h.data.i_size (by decide),flip_product (hy.pow 2) h.data.m_size (by decide),
    flip_pow hy 2 rfl,flip_y,h.reverse_i] at hh
  linear_combination -hh

end J2.ThreeEightyFour.Atlas
