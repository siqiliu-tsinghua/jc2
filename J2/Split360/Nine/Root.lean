module

public import J2.Split360.Nine.Transport

/-! # Finite root iteration with unit constant term -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

def root (m : ℕ) (P : Plane K) : ℕ → Plane K
  | 0 => 1
  | n+1 =>
    let R := root m P n
    R + MvPolynomial.C (m:K)⁻¹ * (P-R^m)

theorem root_bound {w : Weight} (h : Bound w P 0) (m n : ℕ) : Bound w (root m P n) 0 := by
  induction n with
  | zero => simpa [root] using (bound_C w (1:K))
  | succ n ih =>
    rw [root]
    exact ih.add ((h.sub (by simpa using ih.pow m)).C_mul _)

theorem root_map (φ : Plane K →ₐ[K] Plane K) (P : Plane K) (m n : ℕ) :
    φ (root m P n)=root m (φ P) n := by
  induction n with
  | zero => simp [root]
  | succ n ih =>
    have he (a : K) : φ (MvPolynomial.C a)=MvPolynomial.C a := φ.commutes a
    rw [root,root,map_add,map_mul,map_sub,map_pow,ih,he]

theorem root_congr (h : R ∣ P-Q) (m n : ℕ) :
    R ∣ root m P n-root m Q n := by
  induction n with
  | zero => simp [root]
  | succ n ih =>
    have ht : R ∣ root m P n^m-root m Q n^m := by
      rw [← geom_sum₂_mul]
      exact dvd_mul_of_dvd_right ih _
    rw [root,root]
    convert dvd_add ih ((dvd_sub h ht).mul_left (MvPolynomial.C (m:K)⁻¹)) using 1
    ring

theorem root_border (h : border P=1) (m n : ℕ) : border (root m P n)=1 := by
  induction n with
  | zero => simp [root]
  | succ n ih => rw [root,map_add,map_mul,map_sub,map_pow,h,ih];simp

theorem root_unique [CharZero K] (hm : 0<m) (hp : border P=1) (hq : border Q=1)
    (h : x K^n ∣ P^m-Q^m) : x K^n ∣ P-Q := by
  rw [← geom_sum₂_mul] at h
  apply x_pow_cancel _ h
  simp [map_sum,hp,hq,hm.ne']

theorem root_pow [CharZero K] (hm : 0<m) (hp : border P=1) (n : ℕ) :
    x K^n ∣ P-root m P n^m := by
  induction n with
  | zero => simp
  | succ n ih =>
    let U := root m P (n+1)
    let V := root m P n
    let A := ∑ j ∈ Finset.range m, U^j*V^(m-1-j)
    have ha : border A=(m:K[X]) := by
      simp [A,U,V,map_sum,root_border hp]
    have hd : x K ∣ (1-A*MvPolynomial.C (m:K)⁻¹) := by
      apply x_dvd
      have hn : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      rw [map_sub,map_mul,map_one,ha,border_C,← map_natCast C m,← map_mul,mul_inv_cancel₀ hn,
        map_one,sub_self]
    rw [pow_succ]
    convert mul_dvd_mul ih hd using 1
    have hx : A * (U-V) = U^m - V^m := geom_sum₂_mul ..
    have hu : U-V=MvPolynomial.C (m:K)⁻¹*(P-V^m) := by
      change V+_ - V=_
      ring
    rw [hu] at hx
    change P-U^m=(P-V^m)*_
    linear_combination hx

end J2.Split360.Nine
