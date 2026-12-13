module

public import J2.OneTwentySix.Scale

/-! # The seven nonconstant equations on the lowest layer -/

@[expose] public section
noncomputable section
namespace J2.OneTwentySix
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K} {p q : K}
  {a b c d e f g h : K}

structure Seven (a b c d e f g h : K) : Prop where
  cn : c ≠ 0
  i : -24*a + 6*d = 0
  ii : -12*a*d - 42*b + 18*e = 0
  iii : -30*b*d - 60*c + 30*f = 0
  iv : 12*a*f - 18*b*e - 48*c*d + 42*g = 0
  v : 24*a*g - 6*b*f - 36*c*e + 54*h = 0
  vi : 36*a*h + 6*b*g - 24*c*f = 0
  vii : 18*b*h - 12*c*g = 0

set_option maxHeartbeats 2000000 in
omit [CharZero K] in
theorem Frame.seven (h : Frame P Q p q) :
    Seven (entry P 4 4) (entry P 6 7) p (entry Q 4 3) (entry Q 6 6) (entry Q 8 9) (entry Q 10 12) q := by
  have hp (i : ℕ) (h₀ : i ≠ 1) (h₁ : i ≠ 4) (h₂ : i ≠ 7) (h₃ : i ≠ 10) :
      (endRow 2 P).coeff i = 0 := by
    by_contra hn
    obtain ⟨j,hj,hj'⟩ := h.fst.support hn
    omega
  have hq (i : ℕ) (h₀ : i ≠ 0) (h₁ : i ≠ 3) (h₂ : i ≠ 6) (h₃ : i ≠ 9) (h₄ : i ≠ 12)
      (h₅ : i ≠ 15) : (endRow 3 Q).coeff i = 0 := by
    by_contra hn
    obtain ⟨j,hj,hj'⟩ := h.snd.support hn
    omega
  have p₀ : (endRow 2 P).coeff 1 = 1 := (endRow_coeff P (by decide : 3*2=2*2+2*1)).trans h.p₀
  have p₁ := endRow_coeff P (by decide : 3*4=2*2+2*4)
  have p₂ := endRow_coeff P (by decide : 3*6=2*2+2*7)
  have p₃ : (endRow 2 P).coeff 10 = p := (endRow_coeff P (by decide : 3*8=2*2+2*10)).trans h.fst.corner
  have q₀ : (endRow 3 Q).coeff 0 = 1 := (endRow_coeff Q (by decide : 3*2=2*3+2*0)).trans h.q₀
  have q₁ := endRow_coeff Q (by decide : 3*4=2*3+2*3)
  have q₂ := endRow_coeff Q (by decide : 3*6=2*3+2*6)
  have q₃ := endRow_coeff Q (by decide : 3*8=2*3+2*9)
  have q₄ := endRow_coeff Q (by decide : 3*10=2*3+2*12)
  have q₅ : (endRow 3 Q).coeff 15 = q := (endRow_coeff Q (by decide : 3*12=2*3+2*15)).trans h.snd.corner
  have he := equation h.fst.toRegion h.snd.toRegion h.jacobian
  rw [mul_assoc,mul_assoc (6:Polynomial K)] at he
  have val (i : ℕ) := congrArg (fun p : Polynomial K => p.coeff i) he
  have e₁ := val 3
  have e₂ := val 6
  have e₃ := val 9
  have e₄ := val 12
  have e₅ := val 15
  have e₆ := val 18
  have e₇ := val 21
  norm_num [coeff_ofNat_mul,coeff_product,coeff_derivative,Finset.sum_range_succ,coeff_C]
    at e₁ e₂ e₃ e₄ e₅ e₆ e₇
  simp (disch := decide) only [hp,hq,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,q₄,q₅,mul_zero,
    zero_mul,add_zero,zero_add] at e₁ e₂ e₃ e₄ e₅ e₆ e₇
  refine ⟨h.fst.pn,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination e₁
  · linear_combination e₂
  · linear_combination e₃
  · linear_combination e₄
  · linear_combination e₅
  · linear_combination e₆
  · linear_combination e₇

theorem Seven.solve (w : Seven a b c d e f g h) :
    a ≠ 0 ∧ (a = 5/4 → b = 1/2 ∧ c = 1/12 ∧ d = 5 ∧ e = 16/3 ∧ f = 8/3 ∧
      g = 2/3 ∧ h = 2/27) := by
  obtain ⟨hc,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := w
  have hd : d = 4*a := by linear_combination (1/6)*h₁
  subst d
  have he : e = (8*a^2+7*b)/3 := by linear_combination (1/18)*h₂
  subst e
  have hf : f = 4*a*b+2*c := by linear_combination (1/30)*h₃
  subst f
  have hg : g = 4*a*c+b^2 := by linear_combination (1/42)*h₄
  subst g
  have hh : h = 16*b*c/9 := by linear_combination (1/54)*h₅
  subst h
  have ha : 12*a*c = 5*b^2 := mul_left_cancel₀ hc (by linear_combination (-1/4)*h₇)
  have ht : 2*a*b = 15*c := mul_left_cancel₀ hc
    (by linear_combination (5/16)*h₆ + (3/8)*b*ha)
  have hn : a*b ≠ 0 := right_ne_zero_of_mul (((mul_assoc _ _ _).symm.trans ht).trans_ne (mul_ne_zero (by norm_num) hc))
  have hb : b = 8*a^2/25 := mul_left_cancel₀ (right_ne_zero_of_mul hn)
    (by linear_combination (-1/5)*ha - (4/25)*a*ht)
  refine ⟨left_ne_zero_of_mul hn,?_⟩
  intro h
  rw [h] at hb ht ⊢
  norm_num at hb
  rw [hb] at ht ⊢
  rw [show c = 1/12 by linear_combination (-1/15)*ht]
  norm_num

theorem normalized [IsAlgClosed K] {z J : K} (hp : Band 2 P z) (hq : Band 3 Q z)
    (hz : z ≠ 0) (hJ : J ≠ 0) (hj : jac P Q = MvPolynomial.C J*x K^3) :
    ∃ U V : Plane K, Frame U V (1/12) (2/27) ∧ entry U 4 4 = 5/4 ∧ entry U 6 7 = 1/2 ∧
      entry V 4 3 = 5 ∧ entry V 6 6 = 16/3 ∧ entry V 8 9 = 8/3 ∧ entry V 10 12 = 2/3 := by
  obtain ⟨A,B,p,q,h,_⟩ := adjust hp.sheet hq.sheet hz hJ hj (one_ne_zero (α := K))
  have hn := h.seven.solve.1
  have hc : 5/4/entry A 4 4 ≠ 0 := div_ne_zero (by norm_num) hn
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (5/4/entry A 4 4) (by decide : 0 < 8)
  have ht' : t ≠ 0 := fun he => hc (by rw [← ht,he]; norm_num)
  obtain ⟨U,V,a,b,w,he⟩ := adjust h.fst h.snd one_ne_zero (by norm_num) h.jacobian ht'
  rw [ht,one_pow,mul_one,div_mul_cancel₀ _ hn,h.p₀,div_one] at he
  obtain ⟨e₁,rfl,e₂,e₃,e₄,e₅,rfl⟩ := w.seven.solve.2 he
  exact ⟨U,V,w,he,e₁,e₂,e₃,e₄,e₅⟩

end J2.OneTwentySix
