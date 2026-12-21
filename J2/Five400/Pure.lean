module

public import J2.Five400.Restrict
public import J2.Lower.Exact

/-! # Odd and even multiplicities in the restricted determinant -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


omit [CharZero K] in
theorem pure_at_zero (hp : p ≠ 0) (hz : ∀ z, z ≠ (0:K) → p.eval z ≠ 0) :
    p = C p.leadingCoeff*X^p.natDegree := by
  have he : X^p.natDegree = unitLeading p := by
    apply eq_of_monic_of_dvd_of_natDegree_le (unit_monic hp) (monic_X_pow _)
    · apply GD.dvd_of_orders (unit_monic hp).ne_zero
      intro z
      rw [unit_order hp]
      by_cases h : z = 0
      · subst z
        rw [order_pow X_ne_zero,row_order_zero X,natTrailingDegree_X,mul_one]
        exact order_le_degree _ _
      rw [rootMultiplicity_eq_zero (hz z h)]
      exact Nat.zero_le _
    rw [natDegree_X_pow,unit_degree hp]
  rw [he,unitLeading,mul_comm p,← mul_assoc,← map_mul,mul_inv_cancel₀
    (leadingCoeff_ne_zero.mpr hp),map_one,one_mul]

omit [IsAlgClosed K] in
theorem scaled_order (hp : p ≠ 0) (hz : z ≠ 0) (hr : 0 < p.rootMultiplicity z) (n : ℕ) :
    (X*derivative p-(n:K[X])*p).rootMultiplicity z + 1 = p.rootMultiplicity z := by
  obtain ⟨u,hu,hne⟩ := order_factor hp z
  let m := p.rootMultiplicity z
  let L := X-C z
  let q := X*((m:K[X])*u+L*derivative u)-(n:K[X])*L*u
  have hm : (m:K) ≠ 0 := by exact_mod_cast hr.ne'
  have hq : q.eval z ≠ 0 := by
    simpa [q,L] using mul_ne_zero hz (mul_ne_zero hm hne)
  have ht : L*(X*derivative p-(n:K[X])*p) = L^m*q := by
    have he : L*derivative p = L^m*((m:K[X])*u+L*derivative u) := at_order_derivative hu
    change p = L^m*u at hu
    unfold q
    linear_combination X*he - (n:K[X])*L*hu
  have hl : L ≠ 0 := X_sub_C_ne_zero z
  have hn := mul_ne_zero (pow_ne_zero m hl) (show q ≠ 0 from fun h => hq (by simp [h]))
  have ha := congrArg (rootMultiplicity z) ht
  rw [rootMultiplicity_mul (ht.trans_ne hn),rootMultiplicity_mul hn,order_pow hl,
    show L.rootMultiplicity z = 1 from rootMultiplicity_X_sub_C_self,
    rootMultiplicity_eq_zero hq,mul_one,add_zero,add_comm 1] at ha
  exact ha

/- A nonzero root of the numerator would have odd multiplicity in a square. -/
omit [IsAlgClosed K] in
theorem no_nonzero_root (hJ : J ≠ 0) (he : e ≠ 0) (hf : F ≠ 0)
    (hr : C e*X^2*p*(X*derivative p-(n:K[X])*p) = C J*X^(2*n)*F^2)
    (z : K) (hz : z ≠ 0) : p.eval z ≠ 0 := by
  have hn := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hJ) (pow_ne_zero (2*n) X_ne_zero))
    (pow_ne_zero 2 hf)
  have h₁ := hr.trans_ne hn
  have h₂ := (mul_ne_zero_iff.mp h₁).1
  have hp := (mul_ne_zero_iff.mp h₂).2
  intro hx
  have hm := scaled_order hp hz ((rootMultiplicity_pos hp).mpr hx) n
  have ht := congrArg (rootMultiplicity z) hr
  have hJ' : ¬ (C J*X^(2*n)).IsRoot z := by simp [IsRoot,hz,hJ]
  rw [rootMultiplicity_mul hn,rootMultiplicity_mul h₁,rootMultiplicity_mul h₂,
    rootMultiplicity_eq_zero (show ¬ (C e*X^2).IsRoot z from by simp [IsRoot,hz,he]),
    rootMultiplicity_eq_zero hJ',
    order_pow hf] at ht
  omega

theorem pure_restriction (hJ : J ≠ 0) (he : e ≠ 0) (hd : F.natDegree = 5)
    (hr : C e*X^2*p*(X*derivative p-(n:K[X])*p) = C J*X^(2*n)*F^2) :
    F = C F.leadingCoeff*X^5 ∧ p = C p.leadingCoeff*X^(n+4) := by
  have hf := ne_zero_of_natDegree_gt (show 0 < F.natDegree by omega)
  have hn := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hJ) (pow_ne_zero (2*n) X_ne_zero))
    (pow_ne_zero 2 hf)
  have h₁ := hr.trans_ne hn
  have h₂ := (mul_ne_zero_iff.mp h₁).1
  have hp := (mul_ne_zero_iff.mp h₂).2
  have hu := pure_at_zero hp (no_nonzero_root hJ he hf hr)
  let c := (p.natDegree:K)-n
  have hw : X*derivative p-(n:K[X])*p = C c*p := by
    have h₃ : X*derivative p = (p.natDegree:K[X])*p := by
      conv_lhs => rw [hu,derivative_C_mul,mul_left_comm,scaled_derivative_pow,derivative_X,mul_one]
      conv_rhs => arg 2; rw [hu]
      ring
    rw [h₃,← sub_mul,show C c = _ from (by unfold c; rw [map_sub,map_natCast,map_natCast])]
  rw [hw] at hr h₁
  have hc := (mul_ne_zero_iff.mp h₁).2
  have hc' := C_ne_zero.mp (mul_ne_zero_iff.mp hc).1
  have hd' := congrArg natDegree hr
  rw [natDegree_mul h₂ hc,natDegree_mul (mul_ne_zero (C_ne_zero.mpr he)
    (pow_ne_zero 2 X_ne_zero)) hp,natDegree_C_mul hc',natDegree_mul
    (mul_ne_zero (C_ne_zero.mpr hJ) (pow_ne_zero (2*n) X_ne_zero)) (pow_ne_zero 2 hf),
    natDegree_C_mul he,natDegree_C_mul hJ,natDegree_X_pow,natDegree_X_pow,natDegree_pow,hd] at hd'
  refine ⟨?_,hu.trans (by rw [show p.natDegree = n+4 by omega])⟩
  rw [← hd]
  apply pure_at_zero hf
  intro z hz h
  have ht := congrArg (eval z) hr
  have hn' := no_nonzero_root hJ he hf (by rwa [hw]) z hz
  simp [h,he,hz,hn',hc'] at ht

end J2.Five400
