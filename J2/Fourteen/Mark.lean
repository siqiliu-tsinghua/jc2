module

public import J2.Fourteen.Next

/-! # The possible parameters after dilation in characteristic five -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Good

variable {K E R : Type*} [Field K] [Field E] [CommRing R]
    {f g l : K[X]} {a b c d t u v J : K} {i j n : ℕ}

inductive Mark (f : K[X]) : Prop
  | first (t : K) (ht : t = 0 ∨ t = -1 ∨ t^2+3*t+3 = 0) (hf : f = sparse 1 t)
  | second (t : K) (ht : t = 1 ∨ t = 3) (hf : f = (1+X)^4*bar t)
  | third (t : K) (ht : t = 0 ∨ t = 3) (hf : f = (1+X)^3*bar t)

variable [CharP K 5]

theorem agree5 (he : f^5 = g^5) : f = g := by
  have ht : (f-g)^5 = 0 := by rw [sub_pow_char,he,sub_self]
  simpa [sub_eq_zero] using ht

omit [CharP K 5] in
theorem scaled_eq (h : Digits f g l c) (a : K) (hd : (l*g^21).coeff 25 = d) :
    (dilate a f)^5-(dilate a g)^4 = C (c*a^25)*(X^25*dilate a l) ∧
    2*(d*a^25) = ((dilate a f)^4*(dilate a g)^20).coeff 25 := by
  constructor
  · rw [← map_pow,← map_pow,← map_sub,h.powers,map_mul,map_mul,dilate_C,map_pow,dilate_X,
      mul_pow,← map_pow,map_mul]
    ring
  rw [← map_pow,← map_pow,← map_mul,coeff_dilate,← h.next,hd,mul_assoc]

omit [CharP K 5] in
theorem scale_bar {x₀ : K} (hx : a*x₀^5 = 1) : dilate x₀ (bar a) = bar 1 := by
  rw [bar,map_add,map_mul,dilate_C,map_pow,dilate_X,mul_pow,← map_pow,← mul_assoc,← map_mul,hx,map_one]
  simp [bar]

theorem split₁ (h : Digits f 1 (unit d) c) (hd : (unit d*1^21).coeff 25 = d)
    (ha : c*a^25 = 1) (ht : t^5 = d*a^25) : Mark (dilate a f) := by
  obtain ⟨he,hn⟩ := scaled_eq h a hd
  have hf : dilate a f = sparse 1 t := by
    apply agree5
    rw [sparse_pow,ht]
    rw [ha,unit,map_add,map_mul,dilate_C,map_pow,dilate_X,mul_pow,
      map_one,one_pow,map_one,one_mul] at he
    rw [one_pow,map_one,one_mul,map_mul,map_pow]
    linear_combination he
  rw [hf,map_one,one_pow,mul_one,coeff_sparse,← ht] at hn
  have hh : 2*t*(t+1)^2*(t^2+3*t+3) = 0 := by
    linear_combination hn+(2*t^4+4*t^3+6*t^2+2*t)*five K
  have h₂ : (2:K) ≠ 0 := by simpa using natCast_nonzero (K := K) (p := 5) (by decide : 0 < 2) (by decide)
  simp only [mul_eq_zero,h₂,false_or,pow_eq_zero_iff (by decide : 2 ≠ 0),add_eq_zero_iff_eq_neg,
    or_assoc] at hh
  exact .first t (by simpa [add_eq_zero_iff_eq_neg] using hh) hf

theorem split₂ (h : Digits f (bar b) (bar b^4) c) (hd : (bar b^4*bar b^21).coeff 25 = 0)
    (ha : b*a^5 = 1) (ht : t^5 = c*a^25) : Mark (dilate a f) := by
  obtain ⟨he,hn⟩ := scaled_eq h a hd
  rw [map_pow (dilate a),scale_bar ha,← ht] at he
  have hf : dilate a f = (1+X)^4*bar t := by
    apply agree5
    rw [mul_pow,bar_pow,← pow_mul,mul_comm 4 5,pow_mul,add_pow_char _ _ 5,one_pow,
      show 1+(X:K[X])^5 = bar 1 by simp [bar]]
    linear_combination he
  rw [hf,scale_bar ha,two_next,zero_mul,mul_zero] at hn
  have hh : 3*(t-1)^3*(t-3) = 0 := by
    linear_combination -hn+(-4*t^3+7*t^2-6*t+1)*five K
  have h₃ : (3:K) ≠ 0 := by simpa using natCast_nonzero (K := K) (p := 5) (by decide : 0 < 3) (by decide)
  exact .second t (by simpa [h₃,sub_eq_zero] using hh) hf

theorem split₃ (h : Digits f (bar b^2) (bar b^3) c)
    (hd : (bar b^3*(bar b^2)^21).coeff 25 = -(b^5))
    (ha : b*a^5 = 1) (ht : t^5 = 1+c*a^25) : Mark (dilate a f) := by
  obtain ⟨he,hn⟩ := scaled_eq h a hd
  rw [map_pow (dilate a),map_pow (dilate a),scale_bar ha] at he
  have hf : dilate a f = (1+X)^3*bar t := by
    apply agree5
    rw [mul_pow,bar_pow,← pow_mul,mul_comm 3 5,pow_mul,add_pow_char _ _ 5,one_pow,
      show 1+(X:K[X])^5 = bar 1 by simp [bar],ht,map_add,map_one]
    rw [show (bar (1:K)^2)^4 = bar 1^3*(1+X^25) by
      rw [← pow_mul,show 2*4 = 3+5 by decide,pow_add,bar_pow,one_pow,map_one,one_mul]] at he
    linear_combination he
  rw [hf,map_pow (dilate a),scale_bar ha,three_next,neg_mul,show (25:ℕ) = 5*5 by decide,
    pow_mul a,← mul_pow,ha,one_pow] at hn
  have hh : 2*t^3*(t-3) = 0 := by
    linear_combination -hn+(-2*t^3-1)*five K
  have h₂ : (2:K) ≠ 0 := by simpa using natCast_nonzero (K := K) (p := 5) (by decide : 0 < 2) (by decide)
  exact .third t (by simpa [h₂,sub_eq_zero] using hh) hf

theorem Digits.classify [IsAlgClosed K] (h : Digits f g l c) :
    ∃ a : K, a ≠ 0 ∧ Mark (dilate a f) := by
  have scale {u : K} (hu : u ≠ 0) {n : ℕ} (hn : 0 < n) :
      ∃ a : K, a ≠ 0 ∧ u*a^n = 1 := by
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ hn
    refine ⟨a,fun hz => ?_,by rw [ha,mul_inv_cancel₀ hu]⟩
    rw [hz,zero_pow hn.ne'] at ha
    exact inv_ne_zero hu ha.symm
  obtain ⟨d,hd⟩ : ∃ d, (l*g^21).coeff 25 = d := ⟨_,rfl⟩
  rcases h.split hd with ⟨rfl,rfl⟩|⟨b,hb,rfl,rfl,rfl⟩|⟨b,hb,rfl,rfl,rfl⟩
  · have hc : c ≠ 0 := by
      intro hz
      have he := h.powers
      rw [hz,map_zero,zero_mul,sub_eq_zero] at he
      exact h.started (agree5 (by simpa using he)) rfl
    obtain ⟨a,ha,h₁⟩ := scale hc (by decide : 0 < 25)
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (d*a^25) (by decide : 0 < 5)
    exact ⟨a,ha,split₁ h hd h₁ ht⟩
  · obtain ⟨a,ha,h₁⟩ := scale hb (by decide : 0 < 5)
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (c*a^25) (by decide : 0 < 5)
    exact ⟨a,ha,split₂ h hd h₁ ht⟩
  obtain ⟨a,ha,h₁⟩ := scale hb (by decide : 0 < 5)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (1+c*a^25) (by decide : 0 < 5)
  exact ⟨a,ha,split₃ h hd h₁ ht⟩

end J2.Fourteen
