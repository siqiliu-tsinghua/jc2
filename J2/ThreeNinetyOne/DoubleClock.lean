module

public import J2.TripleDoubles.Clock
public import J2.ThreeNinetyOne.DoubleRatio

/-! # The two cubic orbits of doubles on the 52/13 column -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Doubles
open Polynomial TripleDoubles Seventh

variable {K : Type*} [Field K] [CharZero K]
    {a b x y v w J : K} {f S T : K[X]}

omit [CharZero K] in
private theorem away (ha : a ≠ 0) : IsCoprime (X^3-C a) X := by
  refine ⟨-C a⁻¹,C a⁻¹*X^2,?_⟩
  have ht := congrArg (C : K →+* K[X]) (inv_mul_cancel₀ ha)
  rw [map_mul,map_one] at ht
  linear_combination ht

theorem divide (h : Clock 10 13 f S 1) (hd : f.natDegree = 13)
    (hf : f = X*base a b^2) (ha : a ≠ 0) (hb : b ≠ 0) (hn : a ≠ b) :
    ∃ T : K[X], T.natDegree ≤ 3 ∧
      7*X*T*derivative (base a b) - 3*base a b*T - 13*X*base a b*derivative T = 1 := by
  have hx := h.at_root (by simp [hf,IsRoot.def])
    (z := 0)
  obtain ⟨U,hu⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans hx.1)
  have hm := (monic_X_pow_sub_C a (by decide : (3:ℕ) ≠ 0)).mul
    (monic_X_pow_sub_C b (by decide : (3:ℕ) ≠ 0))
  have hN : base a b ≠ 0 := hm.ne_zero
  have he := h.eqn
  rw [hf,hu,derivative_mul,derivative_mul,derivative_pow] at he
  norm_num [map_ofNat] at he
  have hg : 20*X*U*derivative (base a b) - 3*base a b*U -
      13*X*base a b*derivative U = base a b := by
    apply mul_left_cancel₀ (mul_ne_zero X_ne_zero hN)
    linear_combination he
  have hs : IsCoprime (base a b) (derivative (base a b)) := simple ha hb hn
  have hc : IsCoprime (base a b) X := (away ha).mul_left (away hb)
  have hp : base a b ∣ 20*U := hc.dvd_of_dvd_mul_left
    (hs.dvd_of_dvd_mul_right ⟨1+3*U+13*X*derivative U,by linear_combination hg⟩)
  have hp' := dvd_mul_of_dvd_right hp (C (20:K)⁻¹)
  rw [← mul_assoc,← map_ofNat (C : K →+* K[X]) 20,← map_mul,inv_mul_cancel₀ (by norm_num),
    map_one,one_mul] at hp'
  obtain ⟨T,ht⟩ := hp'
  refine ⟨T,?_,?_⟩
  · have hS : S.natDegree ≤ 10 := by
      by_contra! hi
      have := h.degree (by omega) (by omega)
      omega
    have ht' : T ≠ 0 := by intro hz; apply h.nonzero; rw [hu,ht,hz,mul_zero,mul_zero]
    rw [hu,ht,natDegree_mul X_ne_zero (mul_ne_zero hN ht'),natDegree_mul hN ht',
      base,natDegree_mul (monic_X_pow_sub_C a (by decide : (3:ℕ) ≠ 0)).ne_zero
        (monic_X_pow_sub_C b (by decide : (3:ℕ) ≠ 0)).ne_zero,
      natDegree_X_pow_sub_C,natDegree_X_pow_sub_C,natDegree_X] at hS
    omega
  rw [ht,derivative_mul] at hg
  apply mul_left_cancel₀ hN
  linear_combination hg

theorem position (hd : T.natDegree ≤ 3)
    (h : 7*X*T*derivative (base a b) - 3*base a b*T - 13*X*base a b*derivative T = 1) :
    3*a^2-7*a*b+3*b^2 = 0 := by
  let u := a+b
  let v := a*b
  have he : 39*(X^6*T)-18*(C u*(X^3*T))-3*(C v*T)-
      13*(X^7*derivative T-C u*(X^4*derivative T)+C v*(X^1*derivative T)) = 1 := by
    unfold u v
    rw [base,derivative_mul] at h
    norm_num [map_ofNat] at h
    rw [map_add,map_mul]
    linear_combination h
  have hz (n : ℕ) (hn : 3 < n) : T.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have e₀ := congrArg (fun p : K[X] => p.coeff 0) he
  have e₁ := congrArg (fun p : K[X] => p.coeff 3) he
  have e₂ := congrArg (fun p : K[X] => p.coeff 6) he
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_one,coeff_C_mul,coeff_X_pow_mul',
    coeff_derivative] at e₀ e₁ e₂
  norm_num [hz] at e₀ e₁ e₂
  have h₀ : T.coeff 0 ≠ 0 := by intro ht; simp [ht] at e₀
  apply mul_right_cancel₀ h₀
  unfold u v at *
  linear_combination -((a+b)*e₁ + 2*(a*b)*e₂)/6

theorem exclude {p q : K} (hp : doubleEq p = 0) (hq : doubleEq q = 0) (hb : b ≠ 0)
    (he : 3*a^2-7*a*b+3*b^2 = 0) (h : doubleWt p*a^2+doubleWt q*b^2 = 0) : False := by
  apply no_ratio hp hq
  apply mul_right_cancel₀ (pow_ne_zero 4 hb)
  linear_combination (9*doubleWt q*b^2-9*doubleWt p*a^2+31*doubleWt p*b^2)*h +
    doubleWt p^2*(3*a^2+7*a*b+3*b^2)*he

omit [CharZero K] in
theorem weighted (h : DoubleLaw J (9*x^5*(x^3-y^3)^2) v) :
    ∃ p, doubleEq p = 0 ∧
      25*J = -56*9^4*(x^3-y^3)^8*(x^2*v)^7*(doubleWt p*(x^3)^2) := by
  obtain ⟨_,p,hp,he⟩ := h
  exact ⟨p,hp,by rw [he]; ring⟩

theorem conflict (hx : x ≠ 0) (hy : y ≠ 0) (hn : x^3 ≠ y^3)
    (h : Clock 10 13 f S 1) (hd : f.natDegree = 13) (hf : f = X*base (x^3) (y^3)^2)
    (hu : DoubleLaw J (9*x^5*(x^3-y^3)^2) v)
    (hw : DoubleLaw J (9*y^5*(y^3-x^3)^2) w)
    (he : x^2*v + y^2*w = 0) : False := by
  obtain ⟨T,hT,ht⟩ := divide h hd hf (pow_ne_zero 3 hx) (pow_ne_zero 3 hy) hn
  obtain ⟨p,hp,h₁⟩ := weighted hu
  obtain ⟨q,hq,h₂⟩ := weighted hw
  rw [eq_neg_of_add_eq_zero_right he] at h₂
  apply exclude hp hq (pow_ne_zero 3 hy) (position hT ht)
  apply mul_left_cancel₀ (show -56*9^4*(x^3-y^3)^8*(x^2*v)^7 ≠ 0 by
    simp [sub_ne_zero.mpr hn,hx,hu.1])
  linear_combination h₂-h₁

end J2.ThreeNinetyOne.Doubles
