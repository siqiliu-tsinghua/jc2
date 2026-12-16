module

public import J2.TwoRoots.Bracket

/-! # The five rows over a parabolic change of coordinates

Write P = A y² + D y + F and Q = B y³ + H y² + I y + G.
The right hand side is J (y² - L)² for an affine L.
-/

@[expose] public section
noncomputable section
namespace J2.Quartic
open Polynomial

variable {K : Type*} [Field K]

/-- The three highest source rows, shared by the parabolic and quadratic charts. -/
structure FirstRows (A B D H F I L : Polynomial K) (J : K) : Prop where
  a : A.natDegree = 8
  b : B.natDegree = 12
  d : D.natDegree ≤ 8
  l : L.natDegree = 1
  j : J ≠ 0
  top : 2*A*derivative B-3*derivative A*B = C J
  first : D*derivative B+2*A*derivative H-3*derivative D*B-2*derivative A*H = 0
  second : 2*A*derivative I-derivative A*I-3*derivative F*B+D*derivative H-2*derivative D*H =
    -2*C J*L

structure System (A B D H F I G L : Polynomial K) (J : K) : Prop
    extends FirstRows A B D H F I L J where
  third : 2*A*derivative G+D*derivative I-derivative D*I-2*derivative F*H = 0
  last : D*derivative G-derivative F*I = C J*L^2

variable [CharZero K] {A B D H F I G L N : Polynomial K} {J : K}

theorem leading (u v : ℕ) (ha : 0 < A.natDegree) (hn : 0 < N.natDegree)
    (he : u*N*derivative A-v*A*derivative N = F)
    (hd : F.natDegree < N.natDegree + A.natDegree - 1) :
    u*A.natDegree = v*N.natDegree := by
  have hA := leadingCoeff_ne_zero.mpr (show A ≠ 0 from by
    intro h; simp [h] at ha)
  have hN := leadingCoeff_ne_zero.mpr (show N ≠ 0 from by
    intro h; simp [h] at hn)
  have h₁ : A.natDegree + (derivative N).natDegree =
      N.natDegree + (derivative A).natDegree := by rw [natDegree_derivative,natDegree_derivative]; omega
  have h₂ : F.natDegree < N.natDegree + (derivative A).natDegree := by
    rw [natDegree_derivative]; omega
  rw [mul_assoc,mul_assoc (v:Polynomial K)] at he
  have ht := congrArg (fun p : Polynomial K => p.coeff (N.natDegree+(derivative A).natDegree)) he
  rw [coeff_sub,coeff_natCast_mul,coeff_natCast_mul,coeff_eq_zero_of_natDegree_lt h₂,
    coeff_mul_degree_add_degree,← h₁,coeff_mul_degree_add_degree,leadingCoeff_derivative,
    leadingCoeff_derivative] at ht
  have hc : (u:K)*A.natDegree = (v:K)*N.natDegree := by
    apply mul_right_cancel₀ (mul_ne_zero hA hN)
    linear_combination ht
  exact_mod_cast hc

end J2.Quartic
