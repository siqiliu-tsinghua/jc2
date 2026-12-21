module

public import J2.Pair400.Contract
public import J2.TwoTwenty.Frobenius

/-! # 两角按同一局部参数伸缩后的三种首行 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

local notation "L" => Good.linear

/-- The two exponents refer to the cube root. The first factor is marked. -/
inductive Mark (K : Type*) [Field K] : ℕ → ℕ → K → K → Prop
  | ten (a b : K) (ha : a ≠ 0) (test : b/a = 0 ∨ b/a = 1 ∨ tenTest (b/a) = 0) :
      Mark K 24 1 a b
  | two (a b : K) (ha : a ≠ 0) (test : b/a = 0 ∨ b/a = 1 ∨ twoTest (b/a) = 0) :
      Mark K 11 1 a b
  | mixed (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hc : cubic a b = 0) :
      Mark K 24 11 a b

def bin (m n : ℕ) (a b : K) := L a^m*L b^n

theorem Mark.ne (h : Mark K m n a b) : a ≠ 0 := by cases h <;> assumption

theorem Mark.scale (h : Mark K m n a b) (hc : c ≠ 0) : Mark K m n (a*c) (b*c) := by
  have he : b*c/(a*c) = b/a := mul_div_mul_right _ _ hc
  cases h with
  | ten _ _ ha ht => exact .ten _ _ (mul_ne_zero ha hc) (by rwa [he])
  | two _ _ ha ht => exact .two _ _ (mul_ne_zero ha hc) (by rwa [he])
  | mixed _ _ ha hb hab ht =>
    refine .mixed _ _ (mul_ne_zero ha hc) (mul_ne_zero hb hc) (fun h => hab
      (mul_right_cancel₀ hc h)) ?_
    unfold cubic at ht ⊢
    linear_combination c^3*ht

theorem bin_scale (m n : ℕ) (a b c : K) :
    Good.dilate c (bin m n a b) = bin m n (a*c) (b*c) := by
  rw [bin,bin,map_mul,map_pow,map_pow,dilate_linear,dilate_linear]

theorem bin_unit (m n : ℕ) (a b : K) : (bin m n a b).coeff 0 = 1 := by
  simp [bin,coeff_zero_eq_eval_zero,Good.linear]

variable [CharP K 31]

theorem bin_power (m n i : ℕ) (a b : K) : GD.Agree 31 ((bin m n a b)^i)
    (bin (m*i%31) (n*i%31) a b) := by
  rw [bin,bin,mul_pow,← pow_mul,← pow_mul]
  exact (mod31 (Good.linear_zero _) _).mul (mod31 (Good.linear_zero _) _)

theorem mark [IsAlgClosed K] (h : Special f g l) (hu : k.coeff 0 = 1)
    (hf : GD.Agree 31 (k^3) f) :
    ∃ m n a b, Mark K m n a b ∧ GD.Agree 31 k (bin m n a b) := by
  have hk : GD.Agree 31 k (f^21) := by simpa using power31 hu hf 21
  clear hf
  cases h.shape with
  | small a ha => exact (h.small ha).elim
  | large a b ha => exact (h.large ha).elim
  | ten a b ha =>
    have ht := ten_contract h
    rw [← div_mul_cancel₀ b ha] at ht
    exact ⟨24,1,a,b,.ten _ _ ha (ten_test ha ht),hk.trans (bin_power 10 3 21 a b)⟩
  | two a b ha =>
    have ht := two_contract h
    rw [← div_mul_cancel₀ b ha] at ht
    exact ⟨11,1,a,b,.two _ _ ha (two_test ha ht),hk.trans (bin_power 2 3 21 a b)⟩
  | mixed a b ha hb hab =>
    exact ⟨24,11,a,b,.mixed _ _ ha hb hab (h.mixed ha hb),
      hk.trans (bin_power 10 2 21 a b)⟩

end J2.Pair400
