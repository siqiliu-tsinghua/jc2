module

public import J2.Poles.Three
public import J2.HundredEight.FourTerminal

/-! # The two fourfold positions cannot have opposite fourth powers -/

@[expose] public section
noncomputable section
namespace J2.Four363
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}

theorem relation {s p : K} (hT : T.natDegree ≤ 3)
    (h : ((9:K[X])*X^2-C (4*s)*X-C p)*T -
      3*((X^3-C s*X^2+C p*X)*derivative T) = 1) :
    s^4-9*s^2*p+27*p^2 = 0 := by
  have row (i : ℕ) := congrArg (fun A : K[X] => A.coeff i) h
  have e₀ := row 0
  have e₁ := row 1
  have e₂ := row 2
  have e₃ := row 3
  have e₄ := row 4
  have ht (j : ℕ) (hj : 3 < j) : T.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,
    Finset.sum_range_succ,coeff_X_pow,coeff_X,coeff_one,ht,map_ofNat] at e₀ e₁ e₂ e₃ e₄
  have ht₀ : T.coeff 0 ≠ 0 := by intro hh; norm_num [hh] at e₀
  apply mul_right_cancel₀ ht₀
  linear_combination ((18*s*p-s^3)/4)*e₁ + p*(s^2+3*p)*e₂ +
    (7*s*p^2/2)*e₃ + 7*p^3*e₄

omit [CharZero K] in
theorem reduced (hc : Clock 2 3 (X*F^4) (X*F*T) 1) :
    (-F+5*X*derivative F)*T - 3*((X*F)*derivative T) = 1 := by
  have hn : F ≠ 0 := by intro e; exact hc.nz (by rw [e]; simp)
  apply mul_left_cancel₀ (mul_ne_zero X_ne_zero (pow_ne_zero 4 hn))
  have he := hc.eqn
  norm_num [derivative_mul,derivative_pow,map_ofNat] at he
  linear_combination he

theorem clock (h : Clock 2 3 f S 1) (hd : f.natDegree = 9)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (he : f = X*(X-C a)^4*(X-C b)^4) : a^4+b^4 ≠ 0 := by
  have ds : S.natDegree ≤ 6 := by
    by_cases hl : 1 < S.natDegree
    · have := h.degree (by omega) hl
      omega
    omega
  have ho (w : K) (hw : f.IsRoot w) : 1 ≤ S.rootMultiplicity w :=
    (rootMultiplicity_pos h.nonzero).mpr (h.at_root hw).1
  obtain ⟨T,hT⟩ := three_dvd h.nonzero ha hb hab (ho 0 (by simp [he]))
    (ho a (by simp [he])) (ho b (by simp [he]))
  simp only [pow_one] at hT
  have dh : T.natDegree ≤ 3 := by
    have ht : T ≠ 0 := right_ne_zero_of_mul (hT.symm.trans_ne h.nonzero)
    rw [hT,natDegree_mul (by simp [X_sub_C_ne_zero]) ht,natDegree_mul (by simp [X_sub_C_ne_zero]) (X_sub_C_ne_zero _),
      natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C,
      natDegree_X] at ds
    omega
  let F := X^2-C (a+b)*X+C (a*b)
  have hF : F = (X-C a)*(X-C b) := by unfold F; rw [map_add,map_mul]; ring
  have hg : Clock 2 3 (X*F^4) (X*F*T) 1 := by
    rw [hF,mul_pow,← mul_assoc,← mul_assoc,← he,← hT]
    exact h
  have hh := reduced hg
  have hs := relation (s := a+b) (p := a*b) dh (by
    unfold F at hh
    norm_num [derivative_mul,derivative_pow,map_mul,map_ofNat] at hh ⊢
    linear_combination hh)
  intro he'
  have hy : a^2-3*a*b+b^2 = 0 := by
    apply mul_left_cancel₀ (show -5*a*b ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)
    linear_combination hs - he'
  have hz : 7*a^2*b^2 = 0 := by
    linear_combination he' - (a^2+3*a*b+b^2)*hy
  exact (show 7*a^2*b^2 ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) (pow_ne_zero _ hb)) hz

end J2.Four363
