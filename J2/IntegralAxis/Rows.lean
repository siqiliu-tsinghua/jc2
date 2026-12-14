module

public import J2.IntegralAxis.Model

/-! # Four leading rows and two trailing rows of the cubic and quartic Jacobian -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

def br (i l : ℕ) (A B : Polynomial K) :=
  (i:Polynomial K)*A*derivative B-(l:Polynomial K)*derivative A*B

def variation (n : ℕ) (A B U V : Polynomial K) :=
  br (3-n) 4 U B + br 3 (4-n) A V

structure Rows (A B F G H I M N : Polynomial K) (j h : K) (U V : Polynomial K) : Prop where
  angle : br 3 4 A B = C j
  first : variation 1 A B F G = C h
  second : variation 2 A B H I + br 2 3 F G = U
  third : variation 3 A B M N + br 2 2 F I + br 1 3 H G = V

theorem rows (hp : Bound (axis 0) P 3) (hq : Bound (axis 0) Q 4)
    (h₀ : coeffX (jac P Q) 6 = C j) (h₁ : coeffX (jac P Q) 5 = C h)
    (h₂ : coeffX (jac P Q) 4 = U) (h₃ : coeffX (jac P Q) 3 = V) :
    Rows (coeffX P 3) (coeffX Q 4) (coeffX P 2) (coeffX Q 3)
      (coeffX P 1) (coeffX Q 2) (coeffX P 0) (coeffX Q 1) j h U V := by
  have hs : ∀ i : ℕ, 3 < i → coeffX P i = 0 := fun _ hi => hp.coeffX_zero (by omega)
  have ht : ∀ i : ℕ, 4 < i → coeffX Q i = 0 := fun _ hi => hq.coeffX_zero (by omega)
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_dx] at h₀ h₁ h₂ h₃
  norm_num [hs,ht] at h₀ h₁ h₂ h₃
  constructor <;> norm_num [variation,br]
  · linear_combination h₀
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃

theorem low (h₀ : coeffX (jac P Q) 0 = U) (h₂ : coeffX (jac P Q) 2 = V)
    (hF : coeffX P 2 = 0) (hM : derivative (coeffX P 0) = 0) :
    coeffX P 1 * derivative (coeffX Q 0) = U ∧
    3*coeffX P 3*derivative (coeffX Q 0)+br 1 2 (coeffX P 1) (coeffX Q 2) = V := by
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_dx,hF,hM] at h₀ h₂
  norm_num at h₀ h₂
  constructor
  · simpa using h₀
  norm_num [br]
  linear_combination h₂

def pile (f₀ f₁ f₂ f₃ f₄ f₅ f₆ : Polynomial K) : Plane K :=
  x K^0*vertical f₀+x K^1*vertical f₁+x K^2*vertical f₂+x K^3*vertical f₃+
  x K^4*vertical f₄+x K^5*vertical f₅+x K^6*vertical f₆

theorem read_pile (f₀ f₁ f₂ f₃ f₄ f₅ f₆ : Polynomial K)
    (he : jac P Q = pile f₀ f₁ f₂ f₃ f₄ f₅ f₆) :
    coeffX (jac P Q) 6 = f₆ ∧ coeffX (jac P Q) 5 = f₅ ∧
    coeffX (jac P Q) 4 = f₄ ∧ coeffX (jac P Q) 3 = f₃ ∧
    coeffX (jac P Q) 2 = f₂ ∧ coeffX (jac P Q) 0 = f₀ := by
  simp only [he,pile,coeffX_add,coeffX_x_vertical]
  norm_num

theorem Model.four_rows [CharZero K] (h : Model 3 4 P Q R J) :
    ∃ (j l v w t : K), j ≠ 0 ∧ v ≠ 0 ∧
    Rows (coeffX P 3) (coeffX Q 4) (coeffX P 2) (coeffX Q 3)
      (coeffX P 1) (coeffX Q 2) (coeffX P 0) (coeffX Q 1) j l (C w) (C v*X+C t) := by
  let a := R.coeff 0
  let b := R.coeff 1
  let c := R.coeff 2
  let d := R.coeff 3
  have hd : d ≠ 0 := by
    unfold d
    rw [← h.degree,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < R.natDegree by rw [h.degree]; decide)
  have hr : R = C a+C b*X+C c*X^2+C d*X^3 := by
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow,h.degree]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
    rfl
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := read_pile (P := P) (Q := Q)
    (C J*(X+C a)^2) (C (2*J*b)*(X+C a)) (C J*(2*C c*(X+C a)+C b^2))
    (C (2*J*d)*X+C (2*J*(a*d+b*c))) (C (J*(2*b*d+c^2))) (C (2*J*c*d)) (C (J*d^2))
    (by
      rw [h.source,hr,pile]
      norm_num [map_ofNat]
      ring)
  exact ⟨_,_,_,_,_,mul_ne_zero h.jn (pow_ne_zero _ hd),
    mul_ne_zero (mul_ne_zero (by norm_num) h.jn) hd,rows h.first.bound h.second.bound h₀ h₁ h₂ h₃⟩

theorem Model.five_rows (h : Model 2 5 P Q R J) :
    ∃ (a b c w t : K), c ≠ 0 ∧
    Rows (coeffX P 3) (coeffX Q 4) (coeffX P 2) (coeffX Q 3)
      (coeffX P 1) (coeffX Q 2) (coeffX P 0) (coeffX Q 1) (J*c^3) (3*J*b*c^2)
        (C (3*J*c^2)*X+C w) (C (6*J*b*c)*X+C t) ∧
    coeffX (jac P Q) 0 = C J*(X+C a)^3 ∧
    coeffX (jac P Q) 2 = C (3*J)*((X+C a)^2*C c+(X+C a)*C b^2) := by
  let a := R.coeff 0
  let b := R.coeff 1
  let c := R.coeff 2
  have hc : c ≠ 0 := by
    unfold c
    rw [← h.degree,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < R.natDegree by rw [h.degree]; decide)
  have hr : R = C a+C b*X+C c*X^2 := by
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow,h.degree]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
    rfl
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₆⟩ := read_pile (P := P) (Q := Q)
    (C J*(X+C a)^3) (C (3*J*b)*(X+C a)^2) (C (3*J)*((X+C a)^2*C c+(X+C a)*C b^2))
    (C (6*J*b*c)*X+C (J*(6*a*b*c+b^3))) (C (3*J*c^2)*X+C (3*J*(a*c^2+b^2*c)))
    (C (3*J*b*c^2)) (C (J*c^3))
    (by
      rw [h.source,hr,pile]
      norm_num [map_ofNat]
      ring)
  exact ⟨_,_,_,_,_,hc,rows h.first.bound h.second.bound h₀ h₁ h₂ h₃,h₆,h₄⟩

end J2.IntegralAxis
