module

public import J2.Quintic.Shift

/-! # Transport of the bracket through a cleared affine coordinate -/

@[expose] public section
noncomputable section
namespace J2.Quintic
open MvPolynomial

variable {K : Type*} [Field K] {m n d : ℕ} {P Q F T : Plane K} {A H L q : Polynomial K}
  {J : K}

def bracket (m n : ℕ) (F T : Plane K) :=
  y K*jac F T - (n:Plane K)*T*pderiv 0 F + (m:Plane K)*F*pderiv 0 T

theorem coordinate_jac (A : Polynomial K) (d : ℕ) :
    jac (coordinate d A) (y K) = y K^d := by
  rw [coordinate,jac_add_left,jac_mul_left,jac_pow_left,jac_self,jac_y,
    jac_y,vertical_dx]
  simp [x]

theorem pad (P : Plane K) (n : ℕ) :
    y K*jac P (y K^n) = (n:Plane K)*y K^n*pderiv 0 P := by
  rw [jac_pow_right,jac_y]
  cases n with
  | zero => simp
  | succ i => rw [Nat.succ_sub_one,pow_succ]; ring

theorem padded (P Q : Plane K) (m n : ℕ) :
    bracket m n (y K^m*P) (y K^n*Q) = y K^(m+n+1)*jac P Q := by
  have hh : jac (y K^m) (y K^n) = 0 := by rw [jac_pow_left,jac_pow_right,jac_self]; ring
  have hl : pderiv 0 (y K^m*P) = y K^m*pderiv 0 P := by simp [y]
  have hr : pderiv 0 (y K^n*Q) = y K^n*pderiv 0 Q := by simp [y]
  rw [bracket,hl,hr,jac_mul_left,jac_mul_right,jac_mul_right,hh,jac_swap Q (y K^m),
    pow_add,pow_add]
  linear_combination y K^m*Q*(pad P n)-y K^n*P*(pad Q m)

theorem transformed (hp : subst (coordinate d A) (y K) F = y K^m*P)
    (hq : subst (coordinate d A) (y K) T = y K^n*Q) :
    y K^d * subst (coordinate d A) (y K) (bracket m n F T) = y K^(m+n+1)*jac P Q := by
  have hh (R : Plane K) : pderiv 0 (subst (coordinate d A) (y K) R) =
      subst (coordinate d A) (y K) (pderiv 0 R)*y K^d := by
    have ht := jac_subst (coordinate d A) (y K) R (y K)
    rwa [subst_y,coordinate_jac,jac_y,jac_y] at ht
  rw [← padded P Q m n,← hp,← hq,bracket,bracket,jac_subst,coordinate_jac,hh,hh]
  simp only [map_add,map_sub,map_mul,map_natCast,subst_y]
  ring

def quadratic (H : Polynomial K) : Plane K := x K^2+vertical H

def rhs (J : K) (A L : Polynomial K) : Plane K :=
  C J*y K^19*((x K-vertical A)^2-y K^12*vertical L)

theorem shifted (hp : subst (coordinate 6 A) (y K) (quadratic H) = y K^6*P)
    (hq : subst (coordinate 6 A) (y K) T = y K^30*Q)
    (he : jac P Q = C J*(x K^2-vertical L)) :
    bracket 6 30 (quadratic H) T = rhs J A L := by
  apply coordinate_injective 6 A
  apply mul_left_cancel₀ (pow_ne_zero 6 (show y K ≠ 0 from X_ne_zero _))
  rw [transformed hp hq,he,rhs,map_mul,map_mul,map_pow,subst_C,subst_y,map_sub,
    map_pow,map_sub,subst_x,subst_vertical,map_mul,map_pow,subst_y,subst_vertical,
    coordinate,add_sub_cancel_right]
  ring

end J2.Quintic
