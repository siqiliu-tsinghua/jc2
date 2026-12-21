module

public import J2.Pair400.Polar
public import J2.Pair400.Resolution

/-! # 读出归一化前的前三行方程 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open TwoTwenty

theorem coefficients (J : K) :
    let T := MvPolynomial.C J*x K^31*(1-x K*y K^2)^7
    slice T 0 = C J*X^31 ∧ slice T 1 = 0 ∧ slice T 2 = -7*X*(C J*X^31) := by
  have hx : MvPolynomial.C J*x K^31*(1-x K*y K^2)^7 =
      MvPolynomial.C J*(x K^31*y K^0) + MvPolynomial.C (-7*J)*(x K^32*y K^2) +
      MvPolynomial.C (21*J)*(x K^33*y K^4) + MvPolynomial.C (-35*J)*(x K^34*y K^6) +
      MvPolynomial.C (35*J)*(x K^35*y K^8) + MvPolynomial.C (-21*J)*(x K^36*y K^10) +
      MvPolynomial.C (7*J)*(x K^37*y K^12) + MvPolynomial.C (-J)*(x K^38*y K^14) := by
    simp only [map_mul,map_neg,map_ofNat]
    ring
  dsimp only
  rw [hx]
  simp only [slice_add,slice_scale,slice_xy]
  norm_num [map_ofNat]
  ring

structure Rows0 (P Q : Plane K) (J : K) : Prop where
  head : GD.theta 4 3 (slice P 0) (slice Q 0) = C J*X^31
  line : linear 3 4 1 (slice P 0) (slice Q 0) (slice P 1) (slice Q 1) = 0
  next : linear 3 4 2 (slice P 0) (slice Q 0) (slice P 2) (slice Q 2) +
    pair 3 4 1 1 (slice P 1) (slice Q 1) = -7*X*(C J*X^31)

theorem Band.rows0 (h : Band 3 P) (k : Band 4 Q)
    (he : localJac 15 20 P Q = MvPolynomial.C J*x K^31*(1-x K)^7) :
    Rows0 (bend 3 P) (bend 4 Q) J := by
  have hh := coefficients J
  dsimp only at hh
  rw [← h.source k he,polar_rows,polar_rows,polar_rows] at hh
  norm_num [Finset.sum_range_succ] at hh
  obtain ⟨h₀,h₁,h₂⟩ := hh
  constructor
  · rw [← h₀,GD.theta,pair]
    norm_num
    ring
  · rw [linear,add_comm]; exact h₁
  rw [linear]
  linear_combination h₂

structure Match (r : ℕ) (a c : K) (P : Plane K) (f F H : K[X]) : Prop where
  row0 : slice P 0 = C (c*a^r)*f
  row1 : slice P 1 = C (c*a^(r-1))*F
  row2 : slice P 2 = C (c*a^(r-2))*H

theorem read (P : Plane K) (r : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) :
    ∃ f F H : K[X], Match r a c P f F H := by
  have he (j : ℕ) : slice P j = C (c*a^(r-j))*(C (c*a^(r-j))⁻¹*slice P j) := by
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (by positivity),map_one,one_mul]
  exact ⟨_,_,_,he 0,he 1,he 2⟩

theorem pair_scale (i j : ℕ) (a b : K) (f g : K[X]) :
    pair 3 4 i j (C a*f) (C b*g) = C (a*b)*pair 3 4 i j f g := by
  simp only [pair,GD.radial,derivative_mul,derivative_C,zero_mul,zero_add,map_mul]
  ring

theorem top_scale (i j : ℕ) (a b : K) (f g : K[X]) :
    GD.theta i j (C a*f) (C b*g) = C (a*b)*GD.theta i j f g := by
  simp only [GD.theta,GD.radial,derivative_mul,derivative_C,zero_mul,zero_add,map_mul]
  ring

end J2.Pair400
