module

public import J2.Five400.Balance
public import J2.CommonRow.Coefficient

/-! # The common coefficient at each triple and simple split -/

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



open CommonRow
variable [CharZero K] {δ : K} {Φ : ℕ → Plane K → Plane K → Plane K}

/-- The polynomial solution after clearing the square of the root gap. -/
def primitive (δ : K) : K[X] :=
  -(C (δ^7)*X^16 + C (2*δ^6)*X^17) + C (9*δ^5)*X^18 + C (40*δ^4)*X^19 +
    C (65*δ^3)*X^20 + C (54*δ^2)*X^21 + C (23*δ)*X^22 + C 4*X^23

omit [CharZero K] in
theorem primitive_eq (δ : K) :
    let p := X^3*(X+C δ)
    16*p*derivative (primitive δ)-92*primitive δ*derivative p =
      C (20*δ^2)*p^6 := by
  dsimp only [primitive]
  simp only [map_add,map_neg,derivative_mul,derivative_C,derivative_X_pow,
    derivative_X,zero_mul,add_zero,zero_add,mul_one]
  push_cast
  norm_num [map_ofNat]
  ring

omit [CharZero K] in
theorem coeff_primitive (δ : K) : (primitive δ).coeff 23 = 4 := by
  simp only [primitive,coeff_neg,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem source_coefficient (hδ : δ ≠ 0) (hu : u ≠ 0)
    (hf : f = C u*(X^3*(X+C δ))) (hg : 16*f*derivative g-92*g*derivative f = C J*f^6) :
    20*δ^2*g.coeff 23 = 4*J*u^5 := by
  let p := X^3*(X+C δ)
  have hp := (monic_X_pow 3).mul (monic_X_add_C δ)
  have he : 16*p*derivative g-92*g*derivative p = C (J*u^5)*p^6 := by
    rw [hf,derivative_mul,derivative_C,zero_mul,zero_add] at hg
    apply mul_left_cancel₀ (C_ne_zero.mpr hu)
    rw [map_mul C J (u^5),map_pow]
    unfold p
    linear_combination hg
  have ht := primitive_eq δ
  change 16*p*_ - 92*_ * derivative p = _ at ht
  have hh : RowRel 16 92 p (C (20*δ^2)*g-C (J*u^5)*primitive δ) := by
    unfold RowRel
    norm_num only [map_sub,derivative_mul,derivative_C,zero_mul,zero_add]
    linear_combination C (20*δ^2)*he - C (J*u^5)*ht
  have hn : C (20*δ^2)*g = C (J*u^5)*primitive δ := by
    by_contra hne
    have hv := hh.orders (by decide) hp.ne_zero (sub_ne_zero.mpr hne)
      (by rw [show p = X^3*(X+C δ) from rfl,(monic_X_pow _).natDegree_mul (monic_X_add_C _),
        natDegree_X_pow,natDegree_X_add_C]; decide) 0
    have ho : p.rootMultiplicity 0 = 3 := by
      rw [show p = X^3*(X+C δ) from rfl,rootMultiplicity_mul hp.ne_zero,order_pow X_ne_zero,
        row_order_zero,natTrailingDegree_X,mul_one,rootMultiplicity_eq_zero (by simp [hδ]),add_zero]
    rw [ho] at hv
    omega
  have hx := congrArg (fun v : K[X] => v.coeff 23) hn
  simp only [coeff_C_mul,coeff_primitive] at hx
  linear_combination hx

theorem separation (hab : a ≠ b) (hu : u ≠ 0)
    (hf : f = C u*((X-C a)^3*(X-C b))) (hd : g.natDegree = 23)
    (hg : 16*f*derivative g-92*g*derivative f = C J*f^6) :
    20*(a-b)^2*g.coeff 23 = 4*J*u^5 := by
  have hr : f.comp (X+C a) = C u*(X^3*(X+C (a-b))) := by
    rw [hf,mul_comp,C_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
      sub_comp,X_comp,C_comp,add_sub_assoc,← map_sub]
  have he := congrArg (fun t : K[X] => t.comp (X+C a)) hg
  norm_num only [sub_comp,mul_comp,pow_comp,C_comp,ofNat_comp] at he
  have ht := source_coefficient (g := g.comp (X+C a)) (sub_ne_zero.mpr hab) hu hr
    (J := J) (by simpa only [derivative_comp,derivative_X_add_C,one_mul] using he)
  have hm : (g.comp (X+C a)).natDegree = 23 := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one,hd]
  rw [← hm,coeff_natDegree,leadingCoeff_comp (by simp),(monic_X_add_C _).leadingCoeff,
    one_pow,mul_one,← coeff_natDegree,hd] at ht
  exact ht

theorem source_equation (hF : CommonRow.Expansion 3 4 Φ)
    (hf : f ≠ 0) (hp : border P = f^3) (hq : border Q = f^4)
    (hn : J ≠ 0) (hj : localJac 48 64 P Q = MvPolynomial.C J*x K^100)
    (he : First (Φ 16 P Q) 100 g) :
    16*f*derivative g-92*g*derivative f = C J*f^6 := by
  have ht := hF.jac (D := 16) (P := P) (by decide) (by decide) hf one_ne_zero
    (by rw [map_one,one_mul,hq] : border Q = C 1*f^4) hn hj
  have h₁ := (layer_border hp (pow_ne_zero _ hf) 48).bracket (he.layer 192)
  have h₂ := (ht.layer 240).row
  norm_num [map_mul,map_ofNat] at h₁ h₂
  rw [h₂,derivative_pow] at h₁
  norm_num [map_ofNat] at h₁
  apply mul_left_cancel₀ (show 3*f^2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hf))
  linear_combination h₁

end J2.Five400
