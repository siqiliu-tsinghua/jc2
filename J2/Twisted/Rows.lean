module

public import J2.Twisted.Small

/-! # The three rows of the quadratic source and their discriminant -/

@[expose] public section
noncomputable section
namespace J2.Twisted
open Polynomial

variable {K : Type*} [Field K] {P : Plane K} {h m : Polynomial K} {A B D : K}

theorem rhs_terms (h m : Polynomial K) (A B D : K) :
    rhs h m A B D = along (C A)*y K^2 + along (-2*C A*m)*y K^1 +
      along (C A*m^2+h^4*(C B*X+C D))*y K^0 := by
  norm_num [rhs,moveY,map_ofNat]
  ring

theorem rhs₂ (h m : Polynomial K) (A B D : K) : slice (rhs h m A B D) 2 = C A := by
  rw [rhs_terms,slice_add,slice_add,slice_along_term,slice_along_term,slice_along_term]
  simp

theorem rhs₁ (h m : Polynomial K) (A B D : K) : slice (rhs h m A B D) 1 = -2*C A*m := by
  rw [rhs_terms,slice_add,slice_add,slice_along_term,slice_along_term,slice_along_term]
  simp

theorem rhs₀ (h m : Polynomial K) (A B D : K) :
    slice (rhs h m A B D) 0 = C A*m^2+h^4*(C B*X+C D) := by
  rw [rhs_terms,slice_add,slice_add,slice_along_term,slice_along_term,slice_along_term]
  simp

theorem discr (h m : Polynomial K) (A B D : K) :
    4*slice (rhs h m A B D) 2*slice (rhs h m A B D) 0-slice (rhs h m A B D) 1^2 =
      4*C A*h^4*(C B*X+C D) := by
  rw [rhs₂,rhs₁,rhs₀]; ring

theorem discr_degree [CharZero K] (m : Polynomial K) (D : K) (ha : A ≠ 0) (hb : B ≠ 0) :
    let F := rhs X m A B D
    (4*slice F 2*slice F 0-slice F 1^2).natDegree = 5 := by
  have hd : (C B*X+C D).natDegree = 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,natDegree_C_mul hb,natDegree_X]; decide),
      natDegree_C_mul hb,natDegree_X]
  have hn : C B*X+C D ≠ 0 := fun hz => by simp [hz] at hd
  have hh : (4:Polynomial K)*C A ≠ 0 := mul_ne_zero (by norm_num) (C_ne_zero.mpr ha)
  dsimp only
  rw [discr,natDegree_mul (mul_ne_zero hh (pow_ne_zero _ X_ne_zero)) hn,hd,
    natDegree_mul hh (pow_ne_zero _ X_ne_zero),natDegree_X_pow,
    show (4:Polynomial K)*C A = C (4*A) by rw [map_mul,map_ofNat],natDegree_C]

end J2.Twisted
