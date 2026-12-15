module

public import J2.Poles.Three
public import J2.Poles.SideFace

/-! # Spacing of three fourfold roots from the column clock -/

@[expose] public section
noncomputable section
namespace J2.ThreeQuartets
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] {f S T : K[X]} {a b : K}

def base (a b : K) : K[X] := X*(X-C a)*(X-C b)

omit [CharZero K] in
theorem degree (a b : K) : (base a b).natDegree = 3 := by
  rw [base,(monic_X.mul (monic_X_sub_C a)).natDegree_mul (monic_X_sub_C _),
    monic_X.natDegree_mul (monic_X_sub_C _)]
  simp

theorem spacing (hd : T.natDegree = 2)
    (h : 8*T*derivative (base a b)-12*base a b*derivative T = 1) :
    a+b = 0 ∨ a = 2*b ∨ b = 2*a := by
  have hv : T.coeff 2 ≠ 0 := by
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < T.natDegree by omega))
  have ht (i : ℕ) (hi : 2 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have e₃ := congrArg (fun p : K[X] => p.coeff 3) h
  have e₂ := congrArg (fun p : K[X] => p.coeff 2) h
  have e₁ := congrArg (fun p : K[X] => p.coeff 1) h
  simp only [coeff_sub,coeff_ofNat_mul,coeff_one,coeff_product,coeff_derivative,
    base,coeff_X,coeff_C,Finset.sum_range_succ] at e₃ e₂ e₁
  norm_num [ht] at e₃ e₂ e₁
  have he : T.coeff 2*((a+b)*(a-2*b)*(2*a-b)) = 0 := by
    linear_combination (6*(a+b)*e₂+(2*(a+b)^2+3*a*b)*e₃+9*e₁)/8
  have he' := (mul_eq_zero.mp he).resolve_left hv
  simp only [mul_eq_zero,sub_eq_zero,or_assoc] at he'
  exact he'.imp_right (Or.imp id Eq.symm)

/-- The column clock forces the three equally heavy centres into an arithmetic progression. -/
theorem positions (h : Clock 5 12 f S 1) (hd : f.natDegree = 12)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h₀ : f.rootMultiplicity 0 = 4) (h₁ : f.rootMultiplicity a = 4)
    (h₂ : f.rootMultiplicity b = 4) (hm : f.Monic) :
    a+b = 0 ∨ a = 2*b ∨ b = 2*a := by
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
    rw [ht,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),degree]
  have ht'' : T.natDegree = 2 := by
    have := h.degree (by omega) (by omega)
    omega
  apply spacing ht''
  apply mul_left_cancel₀ (hx ▸ h.nz : base a b^4 ≠ 0)
  have he := h.eqn
  rw [hx,ht,map_one,derivative_mul,derivative_pow] at he
  norm_num [map_ofNat] at he
  linear_combination he

end J2.ThreeQuartets
