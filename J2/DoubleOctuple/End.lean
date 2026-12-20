module

public import J2.DoubleOctuple.Source

/-! # The linear coefficient cannot carry the Jacobian at order 214 -/

@[expose] public section
noncomputable section
namespace J2.DoubleOctuple
open Polynomial Residue FourClusters

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B D u p : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem low_zero (hd : quad p ∣ R) (hr : Low R 2) : R = 0 := by
  obtain ⟨U,rfl⟩ := hd
  by_contra hn
  have hu : U ≠ 0 := fun hz => hn (by rw [hz,mul_zero])
  have hp : quad p ≠ 0 := fun hz => hn (by rw [hz,zero_mul])
  obtain ⟨m,hm⟩ := top_exists (axis 1) hp
  obtain ⟨n,hn⟩ := top_exists (axis 1) hu
  have h₂ : 2 ≤ m := by
    by_contra! h
    have he := hm.bound.slice_zero (j := 2) (by omega)
    exact one_ne_zero (((monic p).top).symm.trans he)
  obtain ⟨d,hd⟩ := MvPolynomial.support_nonempty.mpr hu
  have hh := hn.bound d hd
  rw [wt_axis] at hh
  have he := (hm.mul hn).le hr
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem scalar_part (hd : quad p ∣ along A+along B*y K) : A = 0 := by
  have he := low_zero hd (((along_bound A).mono (by decide)).add
    (((along_bound B).mul (bound_y K (axis 1))).mono (by decide)))
  have he' := congrArg (atCurve 0) he
  simpa using he'

omit [CharZero K] [IsAlgClosed K] in
theorem reduced (h : Forms P Q U V p J a b c) :
    ∃ B : K[X], B.natDegree ≤ 82 ∧ C J*X^214 + (C b*B)*p*X^131 = 0 := by
  obtain ⟨W,A,B,he,_,_,hb⟩ := divide h.height h.low (by decide)
  refine ⟨B+B,(natDegree_add_le ..).trans (max_le hb hb),?_⟩
  apply scalar_part (p := p) (B := C b*(A+A)*X^131)
  obtain ⟨T,ht⟩ := h.source
  rw [he] at ht
  refine ⟨T-2*(y K*W+along B)*(MvPolynomial.C b*x K^131),?_⟩
  simp only [map_add,map_mul,along_C,map_pow,along_X]
  unfold quad at ht ⊢
  linear_combination ht

omit [CharZero K] [IsAlgClosed K] in
theorem Forms.impossible (h : Forms P Q U V p J a b c) : False := by
  obtain ⟨B,hB,he⟩ := reduced h
  have ht : C J*X^83+(C b*B)*p = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 131 (X_ne_zero (R := K)))
    rw [zero_mul,add_mul,mul_assoc (C J),← pow_add]
    exact he
  have hp : IsCoprime X p := by simpa using (coprime_linear h.unit)
  have hd : X^83 ∣ C b*B := by
    apply hp.pow_left.dvd_of_dvd_mul_right
    rw [eq_neg_of_add_eq_zero_right ht]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hh := small hd (lt_of_le_of_lt ((natDegree_C_mul_le ..).trans hB) (by decide))
  rw [hh,zero_mul,add_zero] at ht
  exact mul_ne_zero (C_ne_zero.mpr h.jn) (pow_ne_zero 83 X_ne_zero) ht

theorem Scene.impossible (h : Scene P Q f J z) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := h.forms
  exact g.impossible

end J2.DoubleOctuple
