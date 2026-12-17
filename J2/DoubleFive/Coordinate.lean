module

public import J2.DoubleFive.Span

/-! # Linear coefficient extraction after reduction by the lifted quadratic -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open MvPolynomial

variable {K : Type*} [Field K] (a b d : K) (u v : ℕ)

/-- Coordinate of x^i T^t V^p on x^u T^(v%2) V^(v/2), reducing T² by V. -/
def coord : ℕ → ℕ → ℕ → K
  | 0,i,p => if u = i ∧ v = 2*p then 1 else 0
  | 1,i,p => if u = i ∧ v = 2*p+1 then 1 else 0
  | n+2,i,p =>
    coord n i (p+1) + coord (n+1) i p + a*coord (n+1) (i+1) p +
      b*coord (n+1) (i+2) p - d*coord n (i+3) p

def row : Plane K →ₗ[K] K :=
  (Finsupp.lsum K (fun m : Exponent =>
    (coord a b d u v (m 1) (m 0) 0) • (LinearMap.id : K →ₗ[K] K))).comp
      (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem row_monomial (m : Exponent) (c : K) : row a b d u v (monomial m c) =
    coord a b d u v (m 1) (m 0) 0 * c := by
  unfold row
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,AddMonoidAlgebra.coeffLinearEquiv_apply]
  change (Finsupp.lsum K _) (Finsupp.single m c) = _
  rw [Finsupp.lsum_single]
  rfl

theorem row_scale (c : K) (F : Plane K) :
    row a b d u v (C c*F) = c*row a b d u v F := by rw [C_mul',map_smul,smul_eq_mul]

theorem row_read (t i p : ℕ) :
    row a b d u v (x K^i*y K^t*quad a b d^p) = coord a b d u v t i p := by
  induction p generalizing t i with
  | zero =>
    have hh := row_monomial a b d u v (idx i t) 1
    rw [monomial_pair,idx_left,idx_right,map_one,one_mul,mul_one] at hh
    rw [pow_zero,mul_one,hh]
  | succ p ih =>
    have ht : x K^i*y K^t*quad a b d^(p+1) =
        x K^i*y K^(t+2)*quad a b d^p - x K^i*y K^(t+1)*quad a b d^p -
          C a*(x K^(i+1)*y K^(t+1)*quad a b d^p) -
          C b*(x K^(i+2)*y K^(t+1)*quad a b d^p) +
          C d*(x K^(i+3)*y K^t*quad a b d^p) := by
      rw [pow_succ (quad a b d)]
      conv_lhs => rhs; rhs; rw [quad]
      ring
    rw [ht,map_add,map_sub,map_sub,map_sub,row_scale,row_scale,row_scale,ih,ih,ih,ih,ih,
      coord]
    ring

theorem past (t i p : ℕ) (hi : u < i) : coord a b d u v t i p = 0 := by
  induction t using Nat.strong_induction_on generalizing i p with
  | h t ih =>
    match t with
    | 0 => simp [coord,hi.ne]
    | 1 => simp [coord,hi.ne]
    | n+2 =>
      rw [coord,ih n (by omega) _ _ hi,ih (n+1) (by omega) _ _ hi,
        ih (n+1) (by omega) _ _ (by omega),ih (n+1) (by omega) _ _ (by omega),
        ih n (by omega) _ _ (by omega)]
      ring

theorem row_pad {s : ℕ} (F : Plane K) (hu : u < s) :
    row a b d u v (x K^s*F) = 0 := by
  rw [F.as_sum,Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro m _
  rw [monomial_pair,mul_left_comm,← mul_assoc (x K^s),← pow_add,row_scale,
    ← mul_one (x K^_*y K^_),← pow_zero (quad a b d),row_read,past _ _ _ _ _ _ _ _ (by omega),mul_zero]

theorem Source.read {P Q : Plane K} {J : K} (h : Source P Q J) (hu : u ≤ 32) :
    row a b d u v (localJac 20 24 P Q) = J*coord a b d u v 2 30 0 := by
  obtain ⟨W,hW⟩ := h
  rw [hW,mul_add,← mul_assoc (x K^30) (x K^3),← pow_add,map_add,
    row_pad _ _ _ _ _ W (s := 30+3) (by omega),
    add_zero,mul_left_comm,row_scale,← mul_one (x K^30*y K^2),← pow_zero (quad a b d),row_read]

end J2.DoubleFive
