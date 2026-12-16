module

public import J2.IntegralThree.Drop

/-! # The constant third response and the first coefficient of the folded pair -/

@[expose] public section
noncomputable section
namespace J2.IntegralThree
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] [CharZero K]
    {f g φ A B F G H I M N T : Polynomial K} {j h s u v w a b c d : K}
variable {P Q : Plane K} {R : Polynomial K} {J : K}

omit [CharZero K] in
theorem sources (r : Model 6 3 P Q R J) :
    ∃ j h a b c d : K, j ≠ 0 ∧
    Rows (coeffX P 3) (coeffX Q 4) (coeffX P 2) (coeffX Q 3)
      (coeffX P 1) (coeffX Q 2) (coeffX P 0) (coeffX Q 1) j h (C a) (C b) ∧
    coeffX (jac P Q) 0 = C J*(X+C c) ∧ coeffX (jac P Q) 2 = C d := by
  have hd : R.coeff 6 ≠ 0 := by
    rw [← r.degree,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < R.natDegree by rw [r.degree]; decide)
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := read_pile (P := P) (Q := Q)
    (C J*(X+C (R.coeff 0))) (C (J*R.coeff 1)) (C (J*R.coeff 2))
    (C (J*R.coeff 3)) (C (J*R.coeff 4)) (C (J*R.coeff 5)) (C (J*R.coeff 6))
    (by
      rw [r.source,show 3-2 = 1 by decide,pow_one,pile]
      conv_lhs => rw [R.as_sum_range_C_mul_X_pow,r.degree]
      norm_num [Finset.sum_range_succ]
      ring)
  exact ⟨_,_,_,_,_,_,mul_ne_zero r.jn hd,rows r.first.bound r.second.bound h₀ h₁ h₂ h₃,h₅,h₄⟩

theorem first_bound (r : Model 6 3 P Q R J) (hj : j ≠ 0)
    (hr : Rows (coeffX P 3) (coeffX Q 4) (coeffX P 2) (coeffX Q 3) (coeffX P 1)
      (coeffX Q 2) (coeffX P 0) (coeffX Q 1) j h (C a) (C b)) :
    (coeffX P 2).natDegree ≤ 5 := by
  by_cases hF : coeffX P 2 = 0
  · simp [hF]
  have ha := r.first.degree
  have hb := r.second.degree
  have hf := r.first.low 2 (by decide)
  have hh := r.first.low 1 (by decide)
  have ht := r.first.low 0 (by decide)
  obtain ⟨s,u,t,_,he,hg⟩ := hr.flow_first hj ha hf
  rw [he,hg] at hr
  obtain ⟨q,hl⟩ := force_affine 3 s u h 0 0 a b
  simp only [map_zero,zero_mul,zero_add,mul_zero,sub_zero] at hl
  have hd := triple_low (k := 3) (i := 1) s u (he ▸ hf) hh ht
  obtain ⟨l,e,f,g,d,hw⟩ := response ha hb hr.angle hj hd
    (v := 0) (t := q) (by simpa using hr.shear.transport.trans hl)
  rw [zero_div] at hw
  rw [he]
  refine drop (j := j) (B := coeffX Q 4) ⟨by decide,ha,hb,hh,ht,hr.angle,hj,?_,?_,?_,hw⟩
  · right
    by_contra! hz
    apply hF
    rw [he,hz.1,hz.2]
    simp [flow]
  · rw [← he]; exact r.centered.second
  rw [← he]; exact r.centered.third

end J2.IntegralThree
