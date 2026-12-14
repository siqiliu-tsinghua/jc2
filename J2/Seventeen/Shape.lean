module

public import J2.Seventeen.Polar

/-! # Quartics without a triple root and the residual polar line -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K : Type*} [Field K] [CharP K 7] {f g l A B : Polynomial K}
variable [IsAlgClosed K] {T R : K[X]} {a b : K}

omit [IsAlgClosed K] [CharP K 7] in
theorem lin_degree (h : a ≠ 0) : (linear a).natDegree = 1 := by
  rw [linear,add_comm,← map_one C]
  exact natDegree_linear h

omit [IsAlgClosed K] [CharP K 7] in
theorem lin_of_degree (ht : T.coeff 0 = 1) (hd : T.natDegree ≤ 1) :
    T = linear (T.coeff 1) := by
  rw [linear,add_comm,← map_one C,← ht]
  exact eq_X_add_C_of_natDegree_le_one hd

omit [IsAlgClosed K] [CharP K 7] in
theorem rigid_dvd (ha : A.coeff 0 = 1) (hb : B.coeff 0 = 1) (hd : A ∣ B)
    (hl : B.natDegree ≤ A.natDegree) : A = B := by
  obtain ⟨W,rfl⟩ := hd
  have hw : W.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,ha,one_mul,
      ← coeff_zero_eq_eval_zero] at hb
    exact hb
  rw [natDegree_mul (ne_zero ha) (ne_zero hw)] at hl
  rw [eq_C_of_natDegree_eq_zero (show W.natDegree = 0 by omega),hw,map_one,mul_one]

theorem square_case (q : Quartics f g l A B) (t : Split A T 0) :
    ∃ U : K[X], U.coeff 0 = 1 ∧ U.natDegree = 2 ∧ B = U^2 ∧
      A.natDegree ≤ 3 ∧ f = A^3 := by
  obtain ⟨R,hr,hl,hf,hv⟩ := q.factors t
  have hb := budget q t hr hl
  have ht : T = A := by simpa [linear] using t.factor.symm
  subst T
  have he := full_one q
  have hm := natDegree_le_of_dvd (polar_dvd q hr hv)
    (mul_ne_zero (ne_zero hr) (pow_ne_zero _ (polar_ne q.a0)))
  rw [natDegree_mul (ne_zero hr) (pow_ne_zero _ (polar_ne q.a0)),natDegree_pow] at hm
  have hp := polar_degree A
  have hh : R = 1 := by rw [eq_C_of_natDegree_eq_zero (show R.natDegree = 0 by omega),
    hr,map_one]
  subst R
  have ho (x : K) : 2 ∣ B.rootMultiplicity x := by
    have hu := hv x
    rw [rootMultiplicity_eq_zero (by simp [IsRoot] : ¬ (1:K[X]).IsRoot x),add_zero] at hu
    exact hu
  obtain ⟨U,hu,hu'⟩ := power_of_orders q.b0 2 ho
  have hd : B.natDegree = 4 := by omega
  rw [hu',natDegree_pow] at hd
  exact ⟨U,hu,by omega,hu',by omega,by simpa [linear] using hf⟩

omit [IsAlgClosed K] [CharP K 7] in
theorem polar_formula {d : K} (h : 4*d = a+3*b) :
    polar (linear a^3*linear b) = 4*linear a^2*linear d := by
  have hc := congrArg C h
  simp only [map_mul,map_add,map_ofNat] at hc
  rw [polar,derivative_mul,derivative_pow,C_eq_natCast]
  simp only [linear,derivative_add,derivative_one,derivative_C_mul,derivative_X,
    zero_add,mul_one]
  norm_num
  linear_combination -X*(1+C a*X)^2*hc

omit [IsAlgClosed K] in
theorem coprime_four (B : K[X]) : IsCoprime B 4 := by
  refine ⟨0,C (4:K)⁻¹,?_⟩
  rw [zero_mul,zero_add,← map_ofNat C 4,← map_mul,inv_mul_cancel₀ four_ne,map_one]

theorem triple_case (q : Quartics f g l A B) (t : Split A T a) (ha : a ≠ 0) :
    ∃ (b d : K) (R : K[X]), 4*d = a+3*b ∧ R.coeff 0 = 1 ∧
      R.natDegree ≤ 2 ∧ (b = 0 ∨ R.natDegree ≤ 1) ∧
      A = linear a^3*linear b ∧ B = R*linear d^2 ∧ f = linear a^7*linear b^3*R := by
  obtain ⟨R,hr,hl,hf,hv⟩ := q.factors t
  have hb := budget q t hr hl
  let b := T.coeff 1
  let d := (a+3*b)/4
  have hd : 4*d = a+3*b := mul_div_cancel₀ _ four_ne
  have he : T = linear b := lin_of_degree t.base (t.last ha)
  have ht : A = linear a^3*linear b := t.factor.trans (by rw [he])
  have hp : polar A = 4*linear a^2*linear d := by rw [ht,polar_formula hd]
  have hc : IsCoprime B (linear a) := by
    apply q.coprime.of_isCoprime_of_dvd_right
    rw [ht]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have hw := polar_dvd q hr hv
  rw [hp,mul_pow,← mul_assoc,mul_right_comm] at hw
  have hi : B ∣ R*linear d^2 :=
    ((coprime_four B).mul_right hc.pow_right).pow_right.dvd_of_dvd_mul_right hw
  have hm := natDegree_le_of_dvd hi (mul_ne_zero (ne_zero hr) (pow_ne_zero _ (linear_ne _)))
  rw [natDegree_mul (ne_zero hr) (pow_ne_zero _ (linear_ne _)),natDegree_pow] at hm
  have hz := polar_degree B
  have hv' : polar B = polar A := by
    obtain ⟨c,hc⟩ := q.shift
    rw [hc,polar,polar,derivative_add,derivative_C_mul,derivative_pow,C_eq_natCast,derivative_X]
    norm_num
    ring
  have hx : (4:K[X]) ≠ 0 := by
    rw [← map_ofNat C 4]
    exact C_ne_zero.mpr four_ne
  rw [hv',hp,natDegree_mul (mul_ne_zero hx (pow_ne_zero _ (linear_ne _))) (linear_ne _),
    natDegree_mul hx (pow_ne_zero _ (linear_ne _)),natDegree_ofNat,natDegree_pow,
    lin_degree ha] at hz
  have hl' := full_one q
  have h₀ := t.last ha
  have h₁ := congrArg natDegree t.factor
  rw [natDegree_mul (pow_ne_zero _ (linear_ne _)) (ne_zero t.base),
    natDegree_pow,lin_degree ha] at h₁
  have h₂ : (linear d).natDegree ≤ 1 := by
    by_cases h : d = 0
    · simp [h,linear]
    exact (lin_degree h).le
  refine ⟨b,d,R,hd,hr,by omega,?_,ht,rigid_dvd q.b0
    (unit_origin_mul hr (unit_origin_pow (linear_zero d) 2)) hi ?_,by rw [← he,hf]⟩
  · by_cases e : b = 0
    · exact Or.inl e
    have := (congrArg natDegree he).trans (lin_degree e)
    exact Or.inr (by omega)
  rw [natDegree_mul (ne_zero hr) (pow_ne_zero _ (linear_ne _)),natDegree_pow]
  omega

end J2.Seventeen
