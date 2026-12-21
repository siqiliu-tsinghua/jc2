module

public import J2.Pair400.Improve

/-! # 从公共中间行提升三次幂中的一次项 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open GD
variable {D A B L M : K[X]} {W : Plane K}
local notation "MC" => MvPolynomial.C

def middle (A B L : K[X]) := B^3+6*X*A*L*B

theorem middle_swap (A B L : K[X]) : middle A B L = middle L B A := by
  unfold middle
  ring

theorem middle_root [CharZero K] (hc : c ≠ 0) (hm : M.eval 0 = c) (A L : K[X]) (n : ℕ) :
    ∃ B : K[X], B.eval 0 = 1 ∧ X^n ∣ M-C c*middle A B L := by
  induction n with
  | zero => exact ⟨1,eval_one,by simp⟩
  | succ n ih =>
    obtain ⟨B,hb,hh⟩ := ih
    let E := M-C c*middle A B L
    let U := C (3*c)⁻¹
    let Y := B+U*E
    have he : E.eval 0 = 0 := by simp [E,middle,hm,hb]
    have hy : Y.eval 0 = 1 := by simp [Y,hb,he]
    refine ⟨Y,hy,?_⟩
    let R := 1-C c*U*(Y^2+Y*B+B^2+6*X*A*L)
    have hr : X ∣ R := by
      rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      simp only [R,U,eval_sub,eval_one,eval_add,eval_mul,eval_pow,eval_C,hy,hb,eval_X,
        mul_zero,zero_mul,add_zero]
      field_simp
      ring
    rw [pow_succ]
    convert mul_dvd_mul hh hr using 1
    unfold R Y E middle
    ring
end J2.Pair400
