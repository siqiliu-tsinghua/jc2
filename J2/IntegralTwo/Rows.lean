module

public import J2.IntegralTwo.Model
public import J2.IntegralAxis.Cramer

/-! # The four highest Jacobian rows of the quadratic and quintic pair -/

@[expose] public section
noncomputable section
namespace J2.IntegralTwo
open Polynomial IntegralAxis Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

def vari (n : ℕ) (A B U V : Polynomial K) :=
  br (2-n) 5 U B + br 2 (5-n) A V

structure System (A B F G H I N : Polynomial K) (j h : K) (U V : Polynomial K) : Prop where
  angle : br 2 5 A B = C j
  first : vari 1 A B F G = C h
  second : vari 2 A B H I + br 1 4 F G = U
  third : br 2 2 A N + br 1 3 F I + br 0 4 H G = V

theorem rows (hp : Bound (axis 0) P 2) (hq : Bound (axis 0) Q 5)
    (h₀ : coeffX (jac P Q) 6 = C j) (h₁ : coeffX (jac P Q) 5 = C h)
    (h₂ : coeffX (jac P Q) 4 = U) (h₃ : coeffX (jac P Q) 3 = V) :
    System (coeffX P 2) (coeffX Q 5) (coeffX P 1) (coeffX Q 4)
      (coeffX P 0) (coeffX Q 3) (coeffX Q 2) j h U V := by
  have hs : ∀ i : ℕ, 2 < i → coeffX P i = 0 := fun _ hi => hp.coeffX_zero (by omega)
  have ht : ∀ i : ℕ, 5 < i → coeffX Q i = 0 := fun _ hi => hq.coeffX_zero (by omega)
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_dx] at h₀ h₁ h₂ h₃
  norm_num [hs,ht] at h₀ h₁ h₂ h₃
  constructor <;> norm_num [vari,br]
  · linear_combination h₀
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃

theorem QuadraticPair.four_rows [CharZero K] (h : QuadraticPair 3 4 P Q R J) :
    ∃ (j l v w t : K), j ≠ 0 ∧ v ≠ 0 ∧
    System (coeffX P 2) (coeffX Q 5) (coeffX P 1) (coeffX Q 4)
      (coeffX P 0) (coeffX Q 3) (coeffX Q 2) j l (C w) (C v*X+C t) := by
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

end J2.IntegralTwo
