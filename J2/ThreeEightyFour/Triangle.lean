module

public import J2.ThreeQuartets.Spacing
public import J2.ThreeQuartets.Fourth

/-! # Cancellation at three equianharmonic centres -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quartets
open Polynomial Residue Poles ThreeQuartets

variable {K : Type*} [Field K] [CharZero K]
    {f S T : K[X]} {a b J v u t p q r E : K}

theorem spacing (hd : T.natDegree = 1)
    (h : 8*T*derivative (base a b)-24*base a b*derivative T = 1) :
    a^2-a*b+b^2 = 0 := by
  have hv : T.coeff 1 ≠ 0 := by
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < T.natDegree by omega))
  have ht (i : ℕ) (hi : 1 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have e₂ := congrArg (fun p : K[X] => p.coeff 2) h
  have e₁ := congrArg (fun p : K[X] => p.coeff 1) h
  simp only [coeff_sub,coeff_ofNat_mul,coeff_one,coeff_product,coeff_derivative,
    base,coeff_X,coeff_C,Finset.sum_range_succ] at e₂ e₁
  norm_num [ht] at e₂ e₁
  apply mul_left_cancel₀ hv
  linear_combination ((a+b)*e₂)/8 + 3*e₁/16

theorem positions (h : Clock 8 24 f S 1) (hd : f.natDegree = 12)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h₀ : f.rootMultiplicity 0 = 4) (h₁ : f.rootMultiplicity a = 4)
    (h₂ : f.rootMultiplicity b = 4) (hm : f.Monic) :
    a^2-a*b+b^2 = 0 := by
  have hs (z : K) (hz : f.rootMultiplicity z = 4) : 1 ≤ S.rootMultiplicity z :=
    (rootMultiplicity_pos h.nonzero).mpr (h.at_root ((rootMultiplicity_pos h.nz).mp (by omega))).1
  obtain ⟨T,ht⟩ := Poles.three_dvd h.nonzero ha hb hab (hs 0 h₀) (hs a h₁) (hs b h₂)
  simp only [pow_one] at ht
  change S = base a b*T at ht
  have hx : f = base a b^4 := by
    rw [base,mul_pow,mul_pow]
    exact three_exact hm hd ha hb hab h₀ h₁ h₂
  have hn := h.nonzero
  rw [ht] at hn
  have ht' : S.natDegree = 3 + T.natDegree := by
    rw [ht,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),ThreeQuartets.degree]
  have ht'' : T.natDegree = 1 := by
    have := h.degree (by omega) (by omega)
    omega
  apply spacing ht''
  apply mul_left_cancel₀ (hx ▸ h.nz : base a b^4 ≠ 0)
  have he := h.eqn
  rw [hx,ht,map_one,derivative_mul,derivative_pow] at he
  norm_num [map_ofNat] at he
  linear_combination he

theorem distinct (he : E ≠ 0) (hp : Fourth E (p^2)) (hr : Fourth E (r^2))
    (hs : p+q+r = 0) : p^2 ≠ q^2 := by
  intro h
  unfold Fourth at hp hr
  have hx : r^2*(r^2-4*p^2) = 0 := by
    rw [show r = -(p+q) by linear_combination hs]
    linear_combination -(p+q)*(3*p+q)*h
  rcases mul_eq_zero.mp hx with hj|hj
  · rw [hj] at hr
    exact (mul_ne_zero (by norm_num : (25:K) ≠ 0) (pow_ne_zero 2 he)) (by linear_combination hr)
  rw [sub_eq_zero.mp hj] at hr
  have ht : 192*p^2+25*E = 0 := by
    apply mul_left_cancel₀ he
    linear_combination (16*hp-hr)/15
  exact (mul_ne_zero (by norm_num : (575:K) ≠ 0) (pow_ne_zero 2 he)) (by
    linear_combination (192*p^2+215*E)*ht-192*hp)

theorem cancel (hj : J ≠ 0) (h₀ : TwinLaw J v p) (h₁ : TwinLaw J u q)
    (h₂ : TwinLaw J t r) (ha : a ≠ 0) (he : a^2-a*b+b^2 = 0)
    (hv : v+u+t = 0) (hu : a*u+b*t = 0) (hw : p+q+r = 0) : False := by
  have hd : u^2+u*t+t^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination (a*u+(a-b)*t)*hu+t^2*he
  have h₃ : t^3 = u^3 := by linear_combination (t-u)*hd
  have h₄ : v^3 = u^3 := by
    rw [show v = -(u+t) by linear_combination hv]
    linear_combination -(2*u+t)*hd
  have hn := mul_ne_zero hj (pow_ne_zero 3 (h₁.ne hj))
  have hp := fourth h₀ hj
  have hq := fourth h₁ hj
  have hr := fourth h₂ hj
  rw [h₄] at hp
  rw [h₃] at hr
  have hh : p^2 ≠ q^2 := distinct hn hp hr hw
  have hk : p^2 ≠ r^2 := distinct hn hp hq (by linear_combination hw)
  have hm : q^2 ≠ r^2 := distinct hn hq hp (by linear_combination hw)
  unfold Fourth at hp hq hr
  have h₅ : 192*(p^2+q^2)+240*(J*u^3) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
    linear_combination hp-hq
  have h₆ : 192*(p^2+r^2)+240*(J*u^3) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hk)
    linear_combination hp-hr
  exact hm (by linear_combination (h₅-h₆)/192)

end J2.ThreeEightyFour.Quartets
