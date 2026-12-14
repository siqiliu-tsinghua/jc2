module

public import J2.Transfer.Division
public import J2.Quartic.Plane

/-! # Leading terms of a polynomial of degree sixteen in the quadratic chart -/

@[expose] public section
noncomputable section
namespace J2.QuadraticChart
open Polynomial

variable {K : Type*} [Field K] {P U : Plane K} {c t : K}

def principal (c t : K) := delta c^16+MvPolynomial.C t*y K*delta c^15

open MvPolynomial in
theorem leading_pair (h : P = lift c U) (hu : Bound (dir 1 1) U 16)
    (he : (border P).coeff 32 = 1) :
    ∃ t, Bound (dir 2 1) (P-principal c t) 30 := by
  subst P
  have hv := monic_of_lift (m := 16) hu he
  let V := U-y K^16
  have h₁ : Bound (dir 1 1) V 16 := hu.sub (((bound_y K _).pow _).mono (by decide))
  have h₂ : Low V 16 := by
    apply (hv.bound.sub (bound_y_pow K _)).drop_slice
    rw [slice_sub,hv.top,slice_y_pow,ite_eq_left rfl,sub_self]
  let t := entry V 1 15
  let W := V-MvPolynomial.C t*(x K*y K^15)
  have hw : Bound (dir 1 1) W 16 := h₁.sub
    ((((bound_x K (dir 1 1)).mul ((bound_y K _).pow 15)).C_mul t).mono (by decide))
  have hl : Low W 16 := Bound.sub h₂
    ((((bound_x K (axis 1)).mul ((bound_y K _).pow 15)).C_mul t).mono (by decide))
  have hz : entry W 1 15 = 0 := by
    unfold W
    rw [entry_sub,← pow_one (x K),entry_monomial,ite_eq_left ⟨rfl,rfl⟩,sub_self]
  have hb : Bound (dir 1 2) W 30 := by
    intro d hd
    have hu := hw d hd
    have ht := hl d hd
    rw [wt_dir] at hu ⊢
    rw [wt_axis] at ht
    by_contra! h
    have he : d = idx 1 15 := exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
    subst d
    exact mem_support_iff.mp hd hz
  have hB : Bound (dir 2 1) (lift c W) 30 := hb.subst (bound_y _ _) (delta_bound _)
  refine ⟨t,?_⟩
  rw [show lift c W = lift c U-principal c t by
    simp only [W,V,principal,lift,map_sub,map_pow,map_mul,subst_x,subst_y,subst_C]
    ring] at hB
  exact hB

theorem principal_zero (c t : K) :
    border (principal c t) = X^32 + C t*X^31 := by
  simp [principal,delta]; ring

theorem principal_one (c t : K) :
    coeffX (principal c t) 1 = C (-16*c)*X^30+C (-15*c*t)*X^29 := by
  rw [← border_dx]
  norm_num [principal,delta,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,x,y,
    MvPolynomial.pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),map_ofNat]
  ring

theorem principal_two (c t : K) :
    2*coeffX (principal c t) 2 = C (240*c^2)*X^28+C (210*c^2*t)*X^27 := by
  have h₁₅ : MvPolynomial.pderiv 0 (15:Plane K) = 0 := by
    rw [← map_ofNat (MvPolynomial.C : K →+* Plane K),MvPolynomial.pderiv_C]
  have h₁₆ : MvPolynomial.pderiv 0 (16:Plane K) = 0 := by
    rw [← map_ofNat (MvPolynomial.C : K →+* Plane K),MvPolynomial.pderiv_C]
  rw [show (2:Polynomial K) = (↑(1:ℕ)+1:Polynomial K) by norm_num,
    ← coeffX_dx,← border_dx]
  norm_num [h₁₅,h₁₆,principal,delta,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,x,y,
    MvPolynomial.pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),map_ofNat]
  ring

theorem head_coeff (h : Bound (dir 2 1) (P-principal c t) 30) :
    (border P).coeff 31 = t ∧ (coeffX P 1).coeff 30 = -16*c ∧
    (coeffX P 1).coeff 29 = -15*c*t ∧
    2*(coeffX P 2).coeff 28 = 240*c^2 ∧ 2*(coeffX P 2).coeff 27 = 210*c^2*t := by
  have hc (i j : ℕ) (hi : 30 < 2*i+j) :
      (coeffX P i).coeff j = (coeffX (principal c t) i).coeff j := by
    rw [← sub_eq_zero,← coeff_sub,← coeffX_sub,coeffX_coeff]
    by_contra hn
    have := h _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  rw [← coeffX_zero P,hc 0 31 (by decide),hc 1 30 (by decide),hc 1 29 (by decide),
    hc 2 28 (by decide),hc 2 27 (by decide),coeffX_zero,principal_zero,principal_one,
    ← coeff_ofNat_mul,← coeff_ofNat_mul,principal_two]
  norm_num only [coeff_add,coeff_C_mul,coeff_X_pow,ite_true,ite_false,mul_one,mul_zero,
    add_zero,zero_add,and_self]

end J2.QuadraticChart
