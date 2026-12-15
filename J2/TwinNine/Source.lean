module

public import J2.CommonRow.Index
public import J2.Poles.Factors
public import J2.Eightfold.Sum

/-! # The fifth power of the separation at an eightfold and a simple root -/

@[expose] public section
noncomputable section
namespace J2.TwinNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R T U V W A B : Plane K} {f g l L : K[X]} {u v w z a b c δ J : K}
    {F : ℕ → Plane K → Plane K → Plane K}

/-- After translating the eightfold root to zero and clearing the
fifth power of the separation, the source has polynomial primitive below. -/
def primitive (δ : K) : K[X] :=
  - (C (35*δ^6)*X^9 + C (28*δ^5)*X^10 + C (5*δ^4)*X^11 -
    C (15*δ^3)*X^12 + C (135*δ^2)*X^13 + C (405*δ)*X^14 + C 243*X^15)

omit [CharZero K] in
theorem primitive_eq (δ : K) :
    let p := X^8*(X+C δ)
    3*p*derivative (primitive δ)-5*primitive δ*derivative p =
      C (455*δ^5)*p^2 := by
  dsimp only [primitive]
  simp only [map_add,map_sub,map_neg,derivative_mul,derivative_C,derivative_X_pow,
    derivative_X,zero_mul,add_zero,zero_add,mul_one]
  push_cast
  norm_num [map_ofNat]
  ring

omit [CharZero K] in
theorem coeff_primitive (δ : K) : (primitive δ).coeff 15 = -243 := by
  simp only [primitive,coeff_neg,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow]
  norm_num

theorem source_coefficient (hδ : δ ≠ 0) (hu : u ≠ 0)
    (hf : f = C u*(X^8*(X+C δ))) (hg : 3*f*derivative g-5*g*derivative f = C J*f^2) :
    455*δ^5*g.coeff 15 = -243*J*u := by
  let p := X^8*(X+C δ)
  have hp := (monic_X_pow 8).mul (monic_X_add_C δ)
  have he : 3*p*derivative g-5*g*derivative p = C (J*u)*p^2 := by
    rw [hf,derivative_mul,derivative_C,zero_mul,zero_add] at hg
    apply mul_left_cancel₀ (C_ne_zero.mpr hu)
    rw [map_mul C J u]
    unfold p
    linear_combination hg
  have ht := primitive_eq δ
  change 3*p*_ - 5*_ * derivative p = _ at ht
  have hh : RowRel 3 5 p (C (455*δ^5)*g-C (J*u)*primitive δ) := by
    unfold RowRel
    norm_num only [map_sub,derivative_mul,derivative_C,zero_mul,zero_add]
    linear_combination C (455*δ^5)*he - C (J*u)*ht
  have hn : C (455*δ^5)*g = C (J*u)*primitive δ := by
    by_contra hne
    have hv := hh.orders (by decide) hp.ne_zero (sub_ne_zero.mpr hne)
      (by rw [show p = X^8*(X+C δ) from rfl,(monic_X_pow _).natDegree_mul (monic_X_add_C _),
        natDegree_X_pow,natDegree_X_add_C]; decide) 0
    have ho : p.rootMultiplicity 0 = 8 := by
      rw [show p = X^8*(X+C δ) from rfl,rootMultiplicity_mul hp.ne_zero,order_pow X_ne_zero,
        row_order_zero,natTrailingDegree_X,mul_one,rootMultiplicity_eq_zero (by simp [hδ]),add_zero]
    rw [ho] at hv
    omega
  have hx := congrArg (fun v : K[X] => v.coeff 15) hn
  simp only [coeff_C_mul,coeff_primitive] at hx
  linear_combination hx

theorem separation (hab : a ≠ b) (hu : u ≠ 0)
    (hf : f = C u*((X-C a)^8*(X-C b))) (hd : g.natDegree = 15)
    (hg : 3*f*derivative g-5*g*derivative f = C J*f^2) :
    455*(a-b)^5*g.coeff 15 = -243*J*u := by
  have hr : f.comp (X+C a) = C u*(X^8*(X+C (a-b))) := by
    rw [hf,mul_comp,C_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
      sub_comp,X_comp,C_comp,add_sub_assoc,← map_sub]
  have he := congrArg (fun t : K[X] => t.comp (X+C a)) hg
  norm_num only [sub_comp,mul_comp,pow_comp,C_comp,ofNat_comp] at he
  have ht := source_coefficient (g := g.comp (X+C a)) (sub_ne_zero.mpr hab) hu hr
    (J := J) (by simpa only [derivative_comp,derivative_X_add_C,one_mul] using he)
  have hm : (g.comp (X+C a)).natDegree = 15 := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one,hd]
  rw [← hm,coeff_natDegree,leadingCoeff_comp (by simp),(monic_X_add_C _).leadingCoeff,
    one_pow,mul_one,← coeff_natDegree,hd] at ht
  exact ht

/-- When the index reaches the source, the differential equation
remembers the same Jacobian constant on both child charts. -/
theorem source_equation (hF : CommonRow.Expansion 2 3 F)
    (hf : f ≠ 0) (hp : border P = f^2) (hq : border Q = f^3)
    (hn : J ≠ 0) (hj : localJac 6 9 P Q = MvPolynomial.C J*x K^13)
    (he : First (F 3 P Q) 13 g) :
    3*f*derivative g-5*g*derivative f = C J*f^2 := by
  have ht := hF.jac (D := 3) (P := P) (by decide) (by decide) hf one_ne_zero
    (by rw [map_one,one_mul,hq] : border Q = C 1*f^3) hn hj
  have h₁ := (layer_border hp (pow_ne_zero _ hf) 6).bracket (he.layer 18)
  have h₂ := (ht.layer 24).row
  norm_num [map_mul,map_ofNat] at h₁ h₂
  rw [h₂,derivative_pow] at h₁
  norm_num [map_ofNat] at h₁
  apply mul_left_cancel₀ (show 2*f ≠ 0 from mul_ne_zero (by norm_num) hf)
  linear_combination h₁

end J2.TwinNine
