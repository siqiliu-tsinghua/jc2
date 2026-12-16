module

public import J2.TwinNine.Source

/-! # Evaluating the source equation on a fourfold cover with a fivefold origin -/

@[expose] public section
noncomputable section
namespace J2.CoupledNines
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H R T U V W : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t J : K} {i j k m n : ℕ}
variable [CharZero K] {δ : K} {E : ℕ → Plane K → Plane K → Plane K}

def primitive (δ : K) : K[X] :=
  -(C (5*δ^6)*X^6 - C (2*δ^5)*X^10 + C (35*δ^4)*X^14 +
    C (420*δ^3)*X^18 + C (945*δ^2)*X^22 + C (810*δ)*X^26 + C 243*X^30)

omit [CharZero K] in
theorem primitive_eq (δ : K) :
    let p := X^5*(X^4+C δ)
    3*p*derivative (primitive δ)-10*primitive δ*derivative p =
      C (160*δ^5)*p^2 := by
  dsimp only [primitive]
  simp only [map_add,map_sub,map_neg,derivative_mul,derivative_C,derivative_X_pow,
    zero_mul,add_zero,zero_add]
  push_cast
  norm_num [map_ofNat]
  ring

omit [CharZero K] in
theorem coeff_primitive (δ : K) : (primitive δ).coeff 30 = -243 := by
  simp only [primitive,coeff_neg,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow]
  norm_num

theorem source_coefficient (hδ : δ ≠ 0) (hu : u ≠ 0)
    (hf : f = C u*(X^5*(X^4+C δ))) (hg : 3*f*derivative g-10*g*derivative f = C J*f^2) :
    160*δ^5*g.coeff 30 = -243*J*u := by
  let p := X^5*(X^4+C δ)
  have hp' : (X^4+C δ).natDegree = 4 := natDegree_X_pow_add_C ..
  have hp : p ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (ne_zero_of_natDegree_gt (hp'.symm ▸ (by decide : 0 < 4)))
  have he : 3*p*derivative g-10*g*derivative p = C (J*u)*p^2 := by
    rw [hf,derivative_mul,derivative_C,zero_mul,zero_add] at hg
    apply mul_left_cancel₀ (C_ne_zero.mpr hu)
    rw [map_mul C J u]
    unfold p
    linear_combination hg
  have ht := primitive_eq δ
  change 3*p*_ - 10*_ * derivative p = _ at ht
  have hh : RowRel 3 10 p (C (160*δ^5)*g-C (J*u)*primitive δ) := by
    unfold RowRel
    norm_num only [map_sub,derivative_mul,derivative_C,zero_mul,zero_add]
    linear_combination C (160*δ^5)*he - C (J*u)*ht
  have hn : C (160*δ^5)*g = C (J*u)*primitive δ := by
    by_contra hne
    have hv := hh.orders (by decide) hp (sub_ne_zero.mpr hne)
      (by rw [show p = X^5*(X^4+C δ) from rfl,natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),
        natDegree_X_pow,hp']; decide) 0
    have ho : p.rootMultiplicity 0 = 5 := by
      rw [show p = X^5*(X^4+C δ) from rfl,rootMultiplicity_mul hp,order_pow X_ne_zero,
        row_order_zero,natTrailingDegree_X,mul_one,rootMultiplicity_eq_zero (by simp [hδ]),add_zero]
    rw [ho] at hv
    omega
  have hx := congrArg (fun v : K[X] => v.coeff 30) hn
  simp only [coeff_C_mul,coeff_primitive] at hx
  linear_combination hx

theorem source_equation (hF : CommonRow.Expansion 2 3 E)
    (hf : f ≠ 0) (hp : border P = f^2) (hq : border Q = f^3)
    (hn : J ≠ 0) (hj : localJac 6 9 P Q = MvPolynomial.C J*J2.x K^8)
    (he : First (E 3 P Q) 8 g) :
    3*f*derivative g-10*g*derivative f = C J*f^2 := by
  have ht := hF.jac (D := 3) (P := P) (by decide) (by decide) hf one_ne_zero
    (by rw [map_one,one_mul,hq] : border Q = C 1*f^3) hn hj
  have h₁ := (layer_border hp (pow_ne_zero _ hf) 6).bracket (he.layer 18)
  have h₂ := (ht.layer 24).row
  norm_num [map_mul,map_ofNat] at h₁ h₂
  rw [h₂,derivative_pow] at h₁
  norm_num [map_ofNat] at h₁
  apply mul_left_cancel₀ (show 2*f ≠ 0 from mul_ne_zero (by norm_num) hf)
  linear_combination h₁

end J2.CoupledNines
