module

public import J2.Sixfold.Quad.Rows

/-! # The polynomial operator a (X²-1) f' - 2 b X f -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Quad
open Polynomial Twisted

variable {K : Type*} [Field K] {a b n : ℕ} {p q : Polynomial K}

theorem W_eq (a b : ℕ) (p : Polynomial K) :
    W a b p = -(X * eulerOp (2*b) a p) - (a:Polynomial K)*derivative p := by
  norm_num [W,quad,eulerOp,derivative_pow,map_ofNat]
  ring

theorem W_sub (a b : ℕ) (p q : Polynomial K) : W a b (p-q) = W a b p-W a b q := by
  rw [W,W,W,map_sub]; ring

theorem W_scale (a b : ℕ) (p : Polynomial K) (v : K) :
    W a b (C v*p) = C v*W a b p := by
  rw [W,W,derivative_C_mul]; ring

theorem W_coeff (a b : ℕ) (p : Polynomial K) (n : ℕ) :
    (W a b p).coeff (n+1) =
      ((a:K)*n-2*b)*p.coeff n-a*(p.coeff (n+2)*(n+2:K)) := by
  rw [W_eq,coeff_sub,coeff_neg,coeff_X_mul,coeff_eulerOp,coeff_natCast_mul,coeff_derivative]
  push_cast
  ring

theorem W_cap (a b : ℕ) (p : Polynomial K) : (W a b p).natDegree ≤ p.natDegree+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_|n) hn
  · omega
  rw [W_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n+2)]
  ring

theorem W_four : W 1 4 ((quad K)^4) = 0 := by
  rw [W,derivative_pow]
  norm_num [map_ofNat]; ring

variable [CharZero K]

theorem W_degree (hp : p ≠ 0) (hne : a*p.natDegree ≠ 2*b) :
    (W a b p).natDegree = p.natDegree+1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (W_cap a b p)
  rw [W_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < p.natDegree+2),
    coeff_natDegree,zero_mul,mul_zero,sub_zero]
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) (leadingCoeff_ne_zero.mpr hp)

theorem W_low (hp : (W 1 4 p).natDegree ≤ 4) :
    ∃ k : K, (p-C k*(quad K)^4).natDegree ≤ 3 := by
  have bound (f : Polynomial K) (h₁ : (W 1 4 f).natDegree ≤ 4)
      (h₂ : 3 < f.natDegree) : f.natDegree = 8 := by
    by_contra hn
    have hf : f ≠ 0 := by intro hz; simp [hz] at h₂
    rw [W_degree hf (by omega)] at h₁
    omega
  by_cases hn : p.natDegree ≤ 3
  · exact ⟨0,by simp [hn]⟩
  have hd := bound p hp (by omega)
  refine ⟨p.leadingCoeff,?_⟩
  by_contra! hl
  have hw := bound _ (by rw [W_sub,W_scale,W_four,mul_zero,sub_zero]; exact hp) hl
  have hz : (p-C p.leadingCoeff*(quad K)^4).coeff 8 = 0 := by
    rw [coeff_sub,coeff_C_mul,← hd,coeff_natDegree,
      show p.natDegree = ((quad K)^4).natDegree by rw [hd,natDegree_pow,quad_degree],
      (quad_monic.pow 4).coeff_natDegree,mul_one,sub_self]
  have he := leadingCoeff_ne_zero.mpr (show p-C p.leadingCoeff*(quad K)^4 ≠ 0 by
    intro h; simp [h] at hw)
  rw [← coeff_natDegree,hw] at he
  exact he hz

def seven (K : Type*) [Field K] : Polynomial K :=
  16*X^7-56*X^5+70*X^3-35*X

omit [CharZero K] in
theorem W_seven : W 2 7 (seven K) = 70 := by
  norm_num [W,quad,seven,derivative_mul,derivative_pow,map_ofNat]
  ring

theorem seven_deg : (seven K).natDegree = 7 := by
  unfold seven
  simp only [← map_ofNat (C : K →+* Polynomial K)]
  have h₁ : (C (16:K)*X^7-C 56*X^5).natDegree = 7 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    all_goals norm_num [natDegree_C_mul (by norm_num : (16:K) ≠ 0),
      natDegree_C_mul (by norm_num : (56:K) ≠ 0)]
  have h₂ : (C (16:K)*X^7-C 56*X^5+C 70*X^3).natDegree = 7 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, h₁]
    norm_num [h₁,natDegree_C_mul (by norm_num : (70:K) ≠ 0)]
  rw [natDegree_sub_eq_left_of_natDegree_lt, h₂]
  norm_num [h₂,natDegree_C_mul (by norm_num : (35:K) ≠ 0)]

theorem seven_ne : seven K ≠ 0 := fun hz => by
  have hd : (seven K).natDegree = 7 := seven_deg
  simp [hz] at hd

theorem W_unique (he : W 2 7 p = 0) : p = 0 := by
  apply simple_quad.nonresonant (by decide : 0 < 2) (u := 7) _ (by decide)
  norm_num [W,RowRel] at he ⊢
  linear_combination he

theorem W_solve {A : K} (ha : A ≠ 0) (he : C A = -6*W 2 7 p) :
    ∃ v : K, v ≠ 0 ∧ p = C v*seven K := by
  refine ⟨-A/420,div_ne_zero (neg_ne_zero.mpr ha) (by norm_num),?_⟩
  apply sub_eq_zero.mp
  apply W_unique
  rw [W_sub,W_scale,W_seven]
  apply mul_left_cancel₀ (by norm_num : (420:Polynomial K) ≠ 0)
  have ht : 420*C (-A/420) = -C A := by
    rw [← map_ofNat (C : K →+* Polynomial K),← map_mul,mul_div_cancel₀ _ (by norm_num),map_neg]
  linear_combination 70*he - 70*ht

end J2.Sixfold.Quad
