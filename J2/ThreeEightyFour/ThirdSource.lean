module

public import J2.CommonRow.Coefficient

/-! # Evaluating the source equation for the simple centre on a threefold cover -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Sixteenths
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H R T U V W : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t J : K} {i j k m n : ℕ}
variable [CharZero K] {δ : K} {E : ℕ → Plane K → Plane K → Plane K}

def primitive (δ : K) : K[X] :=
  -(C (3*δ^4)*X^2 + C (18*δ^3)*X^5 + C (35*δ^2)*X^8 +
    C (28*δ)*X^11 + C 8*X^14)

omit [CharZero K] in
theorem primitive_eq (δ : K) :
    let p := X^1*(X^3+C δ)
    4*p*derivative (primitive δ)-14*primitive δ*derivative p =
      C (18*δ^3)*p^2 := by
  dsimp only [primitive]
  simp only [map_add,map_neg,derivative_mul,derivative_C,derivative_X_pow,
    zero_mul,add_zero,zero_add]
  push_cast
  norm_num [map_ofNat]
  ring

omit [CharZero K] in
theorem coeff_primitive (δ : K) : (primitive δ).coeff 14 = -8 := by
  simp only [primitive,coeff_neg,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

theorem source_coefficient (hδ : δ ≠ 0) (hu : u ≠ 0)
    (hf : f = C u*(X^1*(X^3+C δ))) (hg : 4*f*derivative g-14*g*derivative f = C J*f^2) :
    18*δ^3*g.coeff 14 = -8*J*u := by
  let p := X^1*(X^3+C δ)
  have hp' : (X^3+C δ).natDegree = 3 := natDegree_X_pow_add_C ..
  have hp : p ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (ne_zero_of_natDegree_gt (hp'.symm ▸ (by decide : 0 < 3)))
  have he : 4*p*derivative g-14*g*derivative p = C (J*u)*p^2 := by
    rw [hf,derivative_mul,derivative_C,zero_mul,zero_add] at hg
    apply mul_left_cancel₀ (C_ne_zero.mpr hu)
    rw [map_mul C J u]
    unfold p
    linear_combination hg
  have ht := primitive_eq δ
  change 4*p*_ - 14*_ * derivative p = _ at ht
  have hh : RowRel 4 14 p (C (18*δ^3)*g-C (J*u)*primitive δ) := by
    unfold RowRel
    norm_num only [map_sub,derivative_mul,derivative_C,zero_mul,zero_add]
    linear_combination C (18*δ^3)*he - C (J*u)*ht
  have hn : C (18*δ^3)*g = C (J*u)*primitive δ := by
    by_contra hne
    have hv := hh.orders (by decide) hp (sub_ne_zero.mpr hne)
      (by rw [show p = X^1*(X^3+C δ) from rfl,natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),
        natDegree_X_pow,hp']; decide) 0
    have ho : p.rootMultiplicity 0 = 1 := by
      rw [show p = X^1*(X^3+C δ) from rfl,rootMultiplicity_mul hp,order_pow X_ne_zero,
        row_order_zero,natTrailingDegree_X,mul_one,rootMultiplicity_eq_zero (by simp [hδ]),add_zero]
    rw [ho] at hv
    omega
  have hx := congrArg (fun v : K[X] => v.coeff 14) hn
  simp only [coeff_C_mul,coeff_primitive] at hx
  linear_combination hx

theorem source_equation (hF : CommonRow.Expansion 2 3 E)
    (hf : f ≠ 0) (hp : border P = f^2) (hq : border Q = f^3)
    (hn : J ≠ 0) (hj : localJac 8 12 P Q = MvPolynomial.C J*J2.x K^10)
    (he : First (E 4 P Q) 10 g) :
    4*f*derivative g-14*g*derivative f = C J*f^2 := by
  have ht := hF.jac (D := 4) (P := P) (by decide) (by decide) hf one_ne_zero
    (by rw [map_one,one_mul,hq] : border Q = C 1*f^3) hn hj
  have h₁ := (layer_border hp (pow_ne_zero _ hf) 8).bracket (he.layer 24)
  have h₂ := (ht.layer 32).row
  norm_num [map_mul,map_ofNat] at h₁ h₂
  rw [h₂,derivative_pow] at h₁
  norm_num [map_ofNat] at h₁
  apply mul_left_cancel₀ (show 2*f ≠ 0 from mul_ne_zero (by norm_num) hf)
  linear_combination h₁

end J2.ThreeEightyFour.Sixteenths
