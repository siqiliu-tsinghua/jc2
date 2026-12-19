module

public import J2.ThreeEightyFour.AtlasTrim

/-! # The first nonzero row and column of the determinant -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

theorem cubic_cancel (he : e ≠ 0) (hf : f ≠ 0)
    (hh : (C e*(X*f))^3 = 3*(X*(X*f))^2*(C (e^2)*g)) :
    3*X*g = C e*f := by
  rw [map_pow] at hh
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (C_ne_zero.mpr he))
    (pow_ne_zero 3 X_ne_zero)) (pow_ne_zero 2 hf))
  linear_combination -hh

variable [CharZero K]

theorem Reduced.d_head (h : Reduced P Q S I M D N F z v d e) :
    border D = C (e/3)*X*(X+C z)^2*(X+C (z-v))^2 := by
  have hh := h.data.raw.cube
  rw [map_mul,border_C,map_mul,border_C,← h.data.col_one,← h.data.col_two] at hh
  have he := cubic_cancel (g := border D) h.data.en h.data.m_nonzero (by
    apply mul_left_cancel₀ (show (4:K[X]) ≠ 0 by norm_num)
    linear_combination hh)
  rw [h.m_head,baseTriple,basePair] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (3:K[X]) ≠ 0 by norm_num) X_ne_zero)
  rw [he,show C e = C (e/3)*3 by rw [← map_ofNat (C : K →+* K[X]) 3,← map_mul,
    div_mul_cancel₀ _ (by norm_num)]]
  ring

variable [IsAlgClosed K]

theorem Reduced.d_row (h : Reduced P Q S I M D N F z v d e) :
    band hor (-1) D = C (e/3*z^2*(z-v)^2)*(X-C d) := by
  have hh := h.data.raw.lead_cube
  rw [band_C,band_C,← h.data.along_one,← h.data.along_two] at hh
  have hn : band hor (-2) M ≠ 0 := by
    rw [h.m_row]
    exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h.data.raw.zn)
      (pow_ne_zero _ (sub_ne_zero.mpr h.data.raw.diff)))) (ray_pair_ne _)
  have he := cubic_cancel h.data.en hn hh
  rw [h.m_row,rayPair] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (3:K[X]) ≠ 0 by norm_num) X_ne_zero)
  rw [he,map_mul,map_mul,map_mul,show C e = C (e/3)*3 by
    rw [← map_ofNat (C : K →+* K[X]) 3,← map_mul,div_mul_cancel₀ _ (by norm_num)]]
  ring

end J2.ThreeEightyFour.Atlas
