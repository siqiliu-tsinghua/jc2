module

public import J2.GD.Flux.TwoFactor
public import J2.GD.Positive.Theta

/-! # The resonant degree of the two-factor flux operator -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] {A B W : Polynomial K} {a b c n : ℕ}

theorem radial_triple (A B W : Polynomial K) :
    (A*B*radial W).coeff (A.natDegree+B.natDegree+W.natDegree) =
      W.natDegree*A.leadingCoeff*B.leadingCoeff*W.leadingCoeff := by
  rw [coeff_mul_add_eq_of_natDegree_le natDegree_mul_le (radial_le _),
    coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl,radial_coeff,
    coeff_natDegree,coeff_natDegree,coeff_natDegree]
  ring

theorem twoFactor_top (a b c : ℕ) (A B W : Polynomial K) :
    (X*twoFactor a b c A B W).coeff (A.natDegree+B.natDegree+W.natDegree) =
      ((a:K)*W.natDegree-b*A.natDegree-c*B.natDegree)*
      A.leadingCoeff*B.leadingCoeff*W.leadingCoeff := by
  have he : X*twoFactor a b c A B W = (a:Polynomial K)*(A*B*radial W)-
      (b:Polynomial K)*(B*W*radial A)-(c:Polynomial K)*(W*A*radial B) := by unfold twoFactor radial; ring
  rw [he,coeff_sub,coeff_sub,coeff_natCast_mul,coeff_natCast_mul,coeff_natCast_mul,
    radial_triple,show A.natDegree+B.natDegree+W.natDegree =
      B.natDegree+W.natDegree+A.natDegree by omega,radial_triple,
    show B.natDegree+W.natDegree+A.natDegree =
      W.natDegree+A.natDegree+B.natDegree by omega,radial_triple]
  ring

theorem twoFactor_bound [CharZero K] (ha : A ≠ 0) (hb : B ≠ 0) (hp : 0 < a)
    (hr : b*A.natDegree+c*B.natDegree ≤ a*n)
    (hl : (twoFactor a b c A B W).natDegree < A.natDegree+B.natDegree+n) :
    W.natDegree ≤ n := by
  by_contra! hn
  have he := Nat.mul_lt_mul_of_pos_left hn hp
  have hc : (a:K)*W.natDegree-b*A.natDegree-c*B.natDegree ≠ 0 := by
    rw [sub_ne_zero,Ne,sub_eq_iff_eq_add]
    exact_mod_cast (show a*W.natDegree ≠ c*B.natDegree+b*A.natDegree by omega)
  have ht := twoFactor_top a b c A B W
  have hd := natDegree_mul_le (p := (X:Polynomial K)) (q := twoFactor a b c A B W)
  rw [natDegree_X] at hd
  rw [coeff_eq_zero_of_natDegree_lt (by omega)] at ht
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (leadingCoeff_ne_zero.mpr ha))
    (leadingCoeff_ne_zero.mpr hb)) (leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (show 0 < W.natDegree by omega)))) ht.symm

end J2.GD
