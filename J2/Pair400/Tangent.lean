module

public import J2.Pair400.Difference

/-! # 两行的共同一阶变分及低次多项式代表 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

open GD
local notation "L" => Good.linear

/-- After dividing the differences of the two pure rows by 3 and 4,
respectively, the same infinitesimal root occurs in both. -/
structure Tangent (k l : K[X]) : Prop extends Line k l where
  pair : ∃ p q : K[X], p ≠ 0 ∧ p.natDegree ≤ 13 ∧ q.natDegree ≤ 18 ∧
    Agree 31 (k^2*l) p ∧ Agree 31 (k^3*l) q

theorem Tangent.congr (h : Tangent k l) (he : Agree 31 k g) : Tangent g l := by
  obtain ⟨w,u,v,hw,hv⟩ := h.first
  obtain ⟨p,q,hp,dp,dq,he₁,he₂⟩ := h.pair
  exact ⟨⟨h.origin,w,u,v,hw,hv.trans (beam_agree (he.lower (by decide)) ..)⟩,
    p,q,hp,dp,dq,((he.symm.pow _).mul (.refl _)).trans he₁,
    ((he.symm.pow _).mul (.refl _)).trans he₂⟩

theorem Tangent.scale (h : Tangent k l) (ha : a ≠ 0) :
    Tangent (Good.dilate a k) (Good.dilate a l) := by
  obtain ⟨w,u,v,hw,hv⟩ := h.first
  obtain ⟨p,q,hp,dp,dq,h₁,h₂⟩ := h.pair
  have e (w u : K) (k : K[X]) :
      Good.dilate a (signal w u k) = signal w (a*u) (Good.dilate a k) := by
    simp only [signal,beam,GD.radial,map_add,map_mul,map_sub,Good.dilate_C,Good.dilate_X,
      Good.derivative_dilate]
    ring
  have he := Good.agree_stretch hv a
  change Agree 10 (Good.dilate a (signal w u l)) (Good.dilate a (signal 0 v k)) at he
  rw [e,e] at he
  refine ⟨⟨by rw [Good.coeff_dilate,h.origin,zero_mul],w,a*u,a*v,
    hw.imp_right (mul_ne_zero ha),he⟩,Good.dilate a p,Good.dilate a q,?_,
    (Good.dilate_degree ..).trans dp,(Good.dilate_degree ..).trans dq,?_,?_⟩
  · intro hz
    apply hp
    ext i
    have hh := congrArg (fun g => coeff g i) hz
    rw [Good.coeff_dilate,coeff_zero] at hh
    rw [coeff_zero]
    exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero i ha)
  · rw [← map_pow,← map_mul]
    exact Good.agree_stretch h₁ a
  rw [← map_pow,← map_mul]
  exact Good.agree_stretch h₂ a

theorem family_degree (m n : ℕ) (t : K) : (family m n t).natDegree ≤ m+n := by
  have h := bin_degree m n (1:K) t
  rw [degree_L one_ne_zero,mul_one] at h
  exact h.le.trans (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left n (degree_L_le t)) _)

theorem coprime_L (ht : t ≠ 1) : IsCoprime (L (1:K)) (L t) := by
  refine ⟨C (t/(t-1)),C (-(1/(t-1))),?_⟩
  have he : C (t-1) ≠ 0 := C_ne_zero.mpr (sub_ne_zero.mpr ht)
  apply mul_left_cancel₀ he
  rw [mul_add,← mul_assoc,← map_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr ht),
    ← mul_assoc,← map_mul,mul_neg,mul_div_cancel₀ _ (sub_ne_zero.mpr ht),Good.linear,
    Good.linear,map_neg,map_one,map_sub,map_one]
  ring

variable [CharP K 31]

theorem Tangent.common (h : Tangent (family m n t) l) :
    ∃ p q : K[X], p ≠ 0 ∧ p.natDegree ≤ 13 ∧ q.natDegree ≤ 18 ∧
      Agree 31 (family (m*2%31) (n*2%31) t*l) p ∧
      Agree 31 (family m n t*p) q := by
  obtain ⟨p,q,hp,dp,dq,h₁,h₂⟩ := h.pair
  refine ⟨p,q,hp,dp,dq,((family_power m n 2 t).symm.mul (.refl _)).trans h₁,?_⟩
  apply ((Agree.refl _).mul h₁.symm).trans
  rw [← mul_assoc,← pow_succ']
  exact h₂

theorem Tangent.high (h : Tangent (family 24 n t) l) (hn : n ≤ 11) :
    ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ 13 ∧ Agree 31 (family 17 (n*2%31) t*l) p ∧
      L (1:K)^7 ∣ L t^n*p := by
  obtain ⟨p,q,hp,dp,dq,h₁,h₂⟩ := h.common
  have hf : Agree 31 (L t^n*p) (L 1^7*q) := by
    apply Agree.trans _ ((Agree.refl _).mul h₂)
    have hh := (pow31 (Good.linear_zero (1:K))).symm.mul (Agree.refl (L t^n*p))
    rw [one_mul,show 31 = 7+24 by decide,pow_add,mul_assoc (L 1^7),← mul_assoc (L 1^24)] at hh
    exact hh
  have he := short_equal hf
    (natDegree_mul_le.trans_lt (by
      rw [natDegree_pow]
      have := Nat.mul_le_mul hn (degree_L_le t)
      omega))
    (natDegree_mul_le.trans_lt (by rw [natDegree_pow,degree_L one_ne_zero]; omega))
  exact ⟨_,hp,dp,h₁,by rw [he]; exact dvd_mul_right _ _⟩

omit [CharP K 31] in
theorem short_of_factor {j : ℕ} (hf : f ≠ 0) (hd : f.natDegree ≤ 13)
    (he : Agree 31 (family 17 n t*l) f) (hj : j ≤ 7) (hj' : 6 ≤ j)
    (hv : L (1:K)^j ∣ f) : Short (17-j) n (13-j) t l := by
  obtain ⟨p,rfl⟩ := hv
  rw [natDegree_mul (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf),natDegree_pow,
    degree_L one_ne_zero] at hd
  refine ⟨by omega,p,right_ne_zero_of_mul hf,by omega,?_⟩
  apply (xpow_cancel (f := L (1:K)^j) (by simp [Good.linear])).mp
  rw [mul_sub,← mul_assoc,family,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : j ≤ 17)]
  exact he

theorem Tangent.separate (h : Tangent (family 24 n t) l) (hn : n ≤ 11) (ht : t ≠ 1) :
    Short 10 (n*2%31) 6 t l := by
  obtain ⟨p,hp,dp,h₁,h₂⟩ := h.high hn
  have hv : L (1:K)^7 ∣ p := (coprime_L ht).pow.dvd_of_dvd_mul_left h₂
  exact short_of_factor hp dp h₁ (by decide : 7 ≤ 7) (by decide) hv

theorem Tangent.joint (h : Tangent (family 24 1 1) l) : False := by
  obtain ⟨p,hp,dp,h₁,h₂⟩ := h.high (by decide)
  have hv : L (1:K)^6 ∣ p := by
    rw [show 7 = 6+1 by decide,pow_succ',pow_one] at h₂
    exact (mul_dvd_mul_iff_left (Good.linear_ne _)).mp h₂
  exact h.toLine.joint (short_of_factor hp dp h₁ (by decide : 6 ≤ 7) (by decide) hv)

theorem Tangent.low (h : Tangent (family 11 1 t) l)
    (ht : t = 0 ∨ t = 1 ∨ twoTest t = 0) : False := by
  obtain ⟨p,q,hp,dp,dq,h₁,h₂⟩ := h.common
  have he := short_equal h₂
    (natDegree_mul_le.trans_lt (by have := family_degree 11 1 t; omega)) (by omega)
  rw [← he] at dq
  change (bin 11 1 1 t*p).natDegree ≤ 18 at dq
  rw [natDegree_mul (bin_ne _ _ _ _) hp,bin_degree,degree_L one_ne_zero] at dq
  by_cases hz : t = 0
  · subst t
    exact h.toLine.single ⟨by decide,p,hp,by omega,h₁⟩
  rw [degree_L hz] at dq
  exact h.toLine.two ⟨by decide,p,hp,by omega,h₁⟩ (ht.resolve_left hz)

theorem Tangent.normal (h : Tangent (family m n t) l) (hm : Mark K m n 1 t) : False := by
  cases hm with
  | ten _ _ _ ht =>
    by_cases hz : t = 1
    · subst t
      exact h.joint
    rw [div_one] at ht
    exact h.toLine.ten (h.separate (by decide) hz)
      (ht.imp_right fun hh => hh.resolve_left hz)
  | two _ _ _ ht => rw [div_one] at ht; exact h.low ht
  | mixed _ _ _ _ ht hc => exact h.toLine.mixed (h.separate (by decide) (Ne.symm ht)) hc

theorem Tangent.impossible (h : Tangent k l) (hm : Mark K m n a b)
    (he : Agree 31 k (bin m n a b)) : False := by
  have ha := inv_ne_zero hm.ne
  have hh := (h.congr he).scale ha
  have hx := hm.scale ha
  rw [bin_scale,mul_inv_cancel₀ hm.ne] at hh
  rw [mul_inv_cancel₀ hm.ne] at hx
  exact Tangent.normal hh hx

end J2.Pair400
