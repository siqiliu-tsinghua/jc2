module

public import J2.Eightfold.Exact
public import J2.Eightfold.Shape

/-! # No degree of the squarefree part survives

For degree ten the auxiliary polynomial is linear. Reducing its
differential equation modulo the proposed square root gives a
multiple of a quintic of degree at most five, with zero linear term.
-/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Light
open Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] [CharZero K] {P g f : Polynomial K} {a b J : K}

theorem linear (hp : P.natDegree = 1) (ha : a ≠ 0)
    (hs : 3*f^2 = C a*P-C b*X^4) : False := by
  obtain ⟨u,hu,v,rfl⟩ := natDegree_eq_one.mp hp
  apply no_quartic (f := f) (α := -v/u) (d := b) (mul_ne_zero ha hu)
  have he : C u*C (-v/u) = -C v := by rw [← map_mul,mul_div_cancel₀ _ hu,map_neg]
  rw [hs,map_mul,mul_assoc (C a),mul_sub,he,sub_neg_eq_add]

theorem quartic (hp : P.natDegree = 4) (hg : g.natDegree = 3)
    (ha : a ≠ 0) (hs : 3*f^2 = C a*P-C b*X^4) (he : C J = -3*aux P g) (hn : J ≠ 0) : False := by
  refine aux_impossible hp hg he hn fun R c hR hr => ?_
  have hf : f.natDegree ≤ 2 := by
    have hh := (congrArg natDegree hs).le.trans (natDegree_sub_le _ _)
    have hd := natDegree_mul_le (p := C b) (q := (X:Polynomial K)^4)
    rw [natDegree_X_pow,natDegree_C] at hd
    rw [← map_ofNat (C : K →+* Polynomial K),natDegree_C_mul (by norm_num),natDegree_pow,
      natDegree_C_mul ha,hp] at hh
    omega
  apply square_shape (a := c*a⁻¹*3) (b := c*a⁻¹*b) hf _ hr
  have h₁ : C a⁻¹*C a = 1 := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  rw [hR]
  simp only [map_mul,map_ofNat]
  linear_combination -C c*C a⁻¹*hs-C c*P*h₁

theorem quintic (hf : f.natDegree = 5) (hg : g.natDegree = 1)
    (ha : a ≠ 0) (hs : 3*f^2 = C a*P-C b*X^4) (he : C J = -3*aux P g) (hn : J ≠ 0) : False := by
  let W := -9*(eulerOp 13 2 f*g+f*eulerOp 0 3 g)
  have hw : C (a*J)+X^4*(C (3*b)*eulerOp 9 3 g) = f*W := by
    have h' : C (a*J) = -3*aux (3*f^2+C b*X^4) g := by
      have hh := aux_scale P g a 1
      rw [map_one,one_mul,mul_one] at hh
      rw [show 3*f^2+C b*X^4 = C a*P by linear_combination hs,hh,map_mul,he]
      ring
    rw [h']
    norm_num [aux,W,eulerOp,derivative_mul,derivative_pow,map_ofNat]
    ring
  have hw₀ : W ≠ 0 := by
    intro h
    have hh := congrArg (eval 0) hw
    simp [h,ha,hn] at hh
  have hf₀ : f ≠ 0 := by intro h; rw [h,natDegree_zero] at hf; contradiction
  have hd : W.natDegree = 0 := by
    have hh := (congrArg natDegree hw).symm.le.trans (natDegree_add_le _ _)
    rw [natDegree_C,natDegree_mul hf₀ hw₀,hf] at hh
    have h₁ := natDegree_mul_le (p := (X:Polynomial K)^4) (q := C (3*b)*eulerOp 9 3 g)
    have h₂ := natDegree_mul_le (p := C (3*b)) (q := eulerOp 9 3 g)
    rw [natDegree_X_pow] at h₁
    rw [natDegree_C] at h₂
    have := euler_le 9 3 g
    omega
  obtain ⟨w,hw'⟩ := natDegree_eq_zero.mp hd
  rw [← hw'] at hw hw₀
  have h₁ := congrArg (fun p => coeff p 1) hw
  have hf₁ : f.coeff 1 = 0 := by
    simpa [coeff_add,coeff_X_pow_mul',coeff_mul_C,coeff_C,C_ne_zero.mp hw₀] using h₁.symm
  have hp₁ : P.coeff 1 = 0 := by
    have hh := congrArg (fun p => coeff p 1) hs
    rw [sq] at hh
    simpa [coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow,coeff_product,
      Finset.sum_range_succ,hf₁,ha] using hh.symm
  have h₀ := congrArg (eval 0) he
  norm_num [aux,eulerOp,eval_ofNat] at h₀
  have hp₀ : P.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact fun h => hn (by simpa [h] using h₀)
  have hg₁ : g.coeff 1 ≠ 0 := by
    rw [← hg,coeff_natDegree,leadingCoeff_ne_zero]
    intro h; rw [h,natDegree_zero] at hg; contradiction
  have hh := congrArg (fun p => coeff p 1) he
  norm_num [coeff_neg,neg_mul,coeff_ofNat_mul,aux,coeff_add,coeff_product,Finset.sum_range_succ,
    coeff_eulerOp,hp₁] at hh
  apply mul_ne_zero hp₀ hg₁
  linear_combination hh/10

theorem impossible [IsAlgClosed K] {U V : Plane K} {F : Family K} (hF : F.Simple)
    (hp : Block U 2 F) (hq : Block V 3 F)
    (hj : jac U V = -(MvPolynomial.C J*y K)) (hd : 0 < F.poly.natDegree) (hn : J ≠ 0) :
    False := by
  obtain ⟨_,_,h₁,h₂⟩ := scaled_pair hp hq hj
  obtain ⟨f,g,a,b,ha,hs,he,hdeg⟩ := relation hF h₁ h₂ hj hd hn
  by_cases h : F.poly.natDegree ≤ 4
  · rcases (show F.poly.natDegree = 1 ∨ F.poly.natDegree = 4 by omega) with h|h
    · exact linear h ha hs
    · exact quartic h (by omega) ha hs he hn
  have h₃ := natDegree_mul_le (p := C b) (q := (X:Polynomial K)^4)
  rw [natDegree_X_pow,natDegree_C] at h₃
  have hf := congrArg natDegree hs
  rw [← map_ofNat (C : K →+* Polynomial K),natDegree_C_mul (by norm_num),natDegree_pow,
    natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C_mul ha]; omega),
    natDegree_C_mul ha] at hf
  exact quintic (by omega) (by omega) ha hs he hn

end J2.Eightfold.Light
