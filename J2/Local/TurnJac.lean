module

public import J2.Local.Turn

/-! # Exact change of the local Jacobian under complementary degree -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
variable {K : Type*} [Field K] {P Q : Plane K} {E F : ℤ}

theorem turn_radial (E : ℤ) (P : Plane K) :
    radial E (turn E P) = turn E (radial E P) := by
  rw [P.as_sum]
  simp only [radial,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [turn_monomial,x,X_mul_pderiv_monomial,X_mul_pderiv_monomial,idx_left,
    map_sub,map_nsmul,turn_monomial,← map_intCast (C : K →+* Plane K),turn_C_mul,turn_monomial]

theorem Bound.turn_y (h : Bound ordinary P E) :
    y K * pderiv 1 (turn E P) = turn E (J2.radial E P - y K * pderiv 1 P) := by
  rw [P.as_sum]
  simp only [J2.radial,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [turn_monomial,y,x,X_mul_pderiv_monomial,X_mul_pderiv_monomial,X_mul_pderiv_monomial,
    idx_right,map_sub,map_sub,map_nsmul,map_nsmul,← map_intCast (C : K →+* Plane K),turn_C_mul,
    turn_monomial,map_intCast,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
  have he : (((E-wt ordinary m).toNat:ℕ):Plane K) =
      (E:Plane K)-(m 0:Plane K)-(m 1:Plane K) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (h _ hm)),wt_ordinary,
      degree_pair,Int.cast_sub,Int.cast_natCast,Nat.cast_add,sub_add_eq_sub_sub]
  rw [he]; ring

theorem Bound.y_partial (h : Bound ordinary P E) :
    Bound ordinary (y K * pderiv 1 P) E :=
  ((bound_y K ordinary).mul (h.partial 1)).mono (by omega)

theorem turn_bracket (hp : Bound ordinary P E) (hq : Bound ordinary Q F) :
    y K * localJac E F (turn E P) (turn F Q) =
      turn (E+F) (-(y K * localJac E F P Q)) := by
  have he : -(y K * localJac E F P Q) =
      radial E P * (radial F Q - y K*pderiv 1 Q) -
      (radial E P - y K*pderiv 1 P)*radial F Q := by unfold localJac; ring
  rw [he,map_sub,(hp.radial E).turn_mul ((hq.radial F).sub hq.y_partial),
    ((hp.radial E).sub hp.y_partial).turn_mul (hq.radial F),← hp.turn_y,← hq.turn_y,
    ← turn_radial,← turn_radial,localJac]
  ring

theorem turn_source (hp : Bound ordinary P E) (hq : Bound ordinary Q F) {j : K} {n : ℕ}
    (hj : localJac E F P Q = C j*x K^n) (hn : E+F = (n:ℤ)+3) :
    localJac E F (turn E P) (turn F Q) = C (-j) * (x K^n * y K) := by
  apply mul_left_cancel₀ (show y K ≠ 0 from X_ne_zero _)
  rw [turn_bracket hp hq,hj,
    show -(y K * (C j*x K^n)) = C (-j) * (x K^n*y K^1) by rw [map_neg]; ring,
    turn_term,hn,show ((n:ℤ)+3-n-↑(1:ℕ)).toNat = 2 by omega]
  ring

end J2
