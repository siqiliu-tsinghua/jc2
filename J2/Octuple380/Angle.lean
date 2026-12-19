module

public import J2.Octuple380.Rows

/-! # The degrees and the two orders at the source -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open Polynomial IntegralAxis
variable {K : Type*} [Field K] {F G : Plane K} {a b c d u v w k t J : K}
    {A B D H I L V W M N f g T : K[X]} {i j n m : ℕ}

theorem System.an (h : System A D B I W H J a b) : A ≠ 0 :=
  ne_zero_of_natDegree_gt (show 0 < A.natDegree by rw [h.da]; decide)
theorem System.bn (h : System A D B I W H J a b) : B ≠ 0 :=
  ne_zero_of_natDegree_gt (show 0 < B.natDegree by rw [h.db]; decide)

theorem System.origin (h : System A D B I W H J a b) : A.coeff 1*D.coeff 2 = J := by
  have he := congrArg (fun R : K[X] => R.coeff 2) h.angle
  have hh (P Q : K[X]) : (P*Q).coeff 2 =
      P.coeff 0*Q.coeff 2+P.coeff 1*Q.coeff 1+P.coeff 2*Q.coeff 0 := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i*Q.coeff j)]
    norm_num [Finset.sum_range_succ]
  norm_num [br,mul_assoc,coeff_ofNat_mul,hh,coeff_derivative,h.a0,h.d0,h.d1] at he
  linear_combination he

theorem System.linear (h : System A D B I W H J a b) : A.coeff 1 ≠ 0 :=
  left_ne_zero_of_mul (h.origin.trans_ne h.jn)

theorem System.quadratic (h : System A D B I W H J a b) : D.coeff 2 ≠ 0 :=
  right_ne_zero_of_mul (h.origin.trans_ne h.jn)

theorem System.dd [CharZero K] (h : System A D B I W H J a b) : D.natDegree = 15 := by
  have hn : D ≠ 0 := by
    intro hz
    exact h.quadratic (by simp [hz])
  by_contra he
  have hv := br_degree (i := 3) (l := 5) h.an hn (by rw [h.da]; omega)
  rw [h.angle,natDegree_C_mul h.jn,natDegree_X_pow,h.da] at hv
  omega

end J2.Octuple380
