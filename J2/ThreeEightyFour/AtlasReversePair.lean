module

public import J2.ThreeEightyFour.AtlasFlipRules
public import J2.ThreeEightyFour.AtlasDetRows

/-! # The bounded pair in ordinary coordinates -/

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

theorem ChainData.reverse_p (h : ChainData P Q S I M D z v d e) :
    flip 16 P = flip 8 S^2+2*(C e*flip 7 I) := by
  rw [h.raw.left,flip_add,flip_pow h.raw.root 2 (by decide),flip_double,
    flip_shift (h.i_size.C_mul _) 9 (by decide),flip_scale]

theorem ChainData.reverse_q (h : ChainData P Q S I M D z v d e) :
    2*flip 24 Q = 2*(flip 8 S^3+3*(flip 8 S*(C e*flip 7 I)))+3*(C (e^2)*flip 6 M) := by
  rw [← flip_double,h.raw.right,baseThree,flip_add,flip_double,flip_add,
    flip_pow h.raw.root 3 (by decide),flip_triple,
    flip_shift (h.raw.root.mul (h.i_size.C_mul _)) 9 (by decide),
    flip_product h.raw.root (h.i_size.C_mul _) rfl,flip_scale,flip_triple,
    flip_shift (h.m_size.C_mul _) 18 (by decide),flip_scale]

theorem ChainData.reverse_det (h : ChainData P Q S I M D z v d e) :
    flip 7 I^2-flip 8 S*flip 6 M = flip 5 D := by
  have hh := congrArg (flip 14) h.det
  rw [flip_sub,flip_pow h.i_size 2 (by decide),flip_product h.raw.root h.m_size (by decide),
    flip_shift h.d_size 9 (by decide)] at hh
  exact hh

omit [CharZero K] in
theorem jac_double (P Q : Plane K) : jac P (2*Q) = 2*jac P Q := by
  rw [two_mul,jac_add_right,two_mul]

omit [CharZero K] in
theorem reverse_identity (S I M : Plane K) (e : K) :
    jac (S^2+2*(C e*I)) (2*(S^3+3*(S*(C e*I)))+3*(C (e^2)*M)) =
    C (-6*e^2)*(jac S (I^2-S*M)-C e*jac I M) := by
  rw [← map_ofNat (C : K →+* Plane K) 2,← map_ofNat (C : K →+* Plane K) 3]
  simp only [jac_add_left,jac_add_right,jac_sub_right,jac_C_mul_left,
    jac_pow_left,jac_pow_right,jac_mul_right,jac_self,jac_C_right]
  rw [jac_swap S I]
  norm_num [map_ofNat]
  ring

theorem ChainData.reverse_bound (h : ChainData P Q S I M D z v d e) (hr : Bound (dir 1 1) R 5)
    (hj : localJac 16 24 P Q = C J*x K^33*R) :
    Bound (dir 1 1) (jac (flip 8 S) (flip 5 D)-C e*jac (flip 7 I) (flip 6 M)) 5 := by
  have hh := flip_jac h.raw.small h.raw.large hr hj
  have hb := ((flip_bound hr).C_mul J).C_mul (2:K)
  rw [← hh,map_ofNat,← jac_double,h.reverse_p,h.reverse_q,reverse_identity,h.reverse_det] at hb
  exact unscale (mul_ne_zero (by norm_num) (pow_ne_zero 2 h.en)) hb

end J2.ThreeEightyFour.Atlas
