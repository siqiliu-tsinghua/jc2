module

public import J2.ElevenThird.Space

/-! # Triangular independence of the third variation above degree forty -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial GD ElevenFive

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


theorem low_pair (h : (f+g).natDegree ≤ n) (hd : f.natDegree ≠ g.natDegree) :
    f.natDegree ≤ n ∧ g.natDegree ≤ n := by
  rcases lt_or_gt_of_ne hd with hl | hl
  · rw [natDegree_add_eq_right_of_natDegree_lt hl] at h
    exact ⟨hl.le.trans h,h⟩
  rw [natDegree_add_eq_left_of_natDegree_lt hl] at h
  exact ⟨h,hl.le.trans h⟩

theorem Reduced.bounds (h : Reduced I) (hi : I ≠ 0) :
    2 ≤ I.natDegree ∧ I.natDegree ≤ 53 ∧ I.natDegree ≠ 20 ∧ I.natDegree ≠ 49 := by
  obtain ⟨hx,hd,h₂,h₄⟩ := h
  have ht := natDegree_le_of_dvd hx hi
  rw [natDegree_X_pow] at ht
  have hc := leadingCoeff_ne_zero.mpr hi
  rw [← coeff_natDegree] at hc
  exact ⟨ht,hd,fun he => hc (he.symm ▸ h₂),fun he => hc (he.symm ▸ h₄)⟩

variable [CharP K 29]

theorem Reduced.pivot (h : Reduced I) (hi : I ≠ 0) :
    (5:K)*12-3*I.natDegree ≠ 0 := by
  have hh := h.bounds hi
  intro hz
  have ht : (((60:ℤ)-3*I.natDegree : ℤ) : K) = 0 := by
    push_cast
    linear_combination hz
  rw [CharP.intCast_eq_zero_iff K 29] at ht
  norm_num at ht
  omega

theorem spectrum (ha : A.natDegree = 12) (h : Reduced I) :
    (theta 5 3 A I).natDegree ≠ 61 ∧ (theta 5 3 A I).natDegree ≠ 32 ∧
    ((theta 5 3 A I).natDegree ≤ 13 → I = 0) := by
  by_cases hi : I = 0
  · simp [hi,theta_eq]
  have hn := ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)
  have ht : (theta 5 3 A I).coeff (A.natDegree+I.natDegree) ≠ 0 := by
    rw [theta_top,ha]
    push_cast
    exact mul_ne_zero (mul_ne_zero (h.pivot hi) (leadingCoeff_ne_zero.mpr hn))
      (leadingCoeff_ne_zero.mpr hi)
  have hd := le_antisymm (theta_le 5 3 A I) (le_natDegree_of_ne_zero ht)
  have := h.bounds hi
  omega

theorem independent (ha : A.natDegree = 12) (hb : B.natDegree = 20) (hr : Reduced I)
    (h : (output A B I a b).natDegree ≤ 40) : I = 0 ∧ a = 0 ∧ b = 0 := by
  have hl : (transportSum A B I a b).natDegree ≤ 13 := by
    by_cases ht : transportSum A B I a b = 0
    · simp [ht]
    have hn := ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)
    rw [output,mul_assoc,natDegree_X_pow_mul _ (mul_ne_zero (pow_ne_zero _ hn) ht),
      natDegree_mul (pow_ne_zero _ hn) ht,natDegree_pow] at h
    omega
  rw [transportSum] at hl
  obtain ⟨hs,ht,hu⟩ := spectrum ha hr
  have hz : a = 0 := by
    by_contra hn
    have hd : (C a*(X^29*A*B)).natDegree = 61 := by
      have h₁ := ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)
      have h₂ := ne_zero_of_natDegree_gt (by omega : 0 < B.natDegree)
      rw [natDegree_C_mul hn,natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) h₁) h₂,
        natDegree_X_pow_mul _ h₁,ha,hb]
    have he := diff_le (hl.trans (by decide : 13 ≤ 32))
      (scalar_le b (natDegree_X_pow (R := K) 32).le)
    rw [add_sub_cancel_right] at he
    have := (low_pair he (hd.symm ▸ hs)).2
    omega
  rw [hz,map_zero,zero_mul,add_zero] at hl
  have he : b = 0 := by
    by_contra hn
    have hd : (C b*(X:K[X])^32).natDegree = 32 := by
      rw [natDegree_C_mul hn,natDegree_X_pow]
    have := (low_pair hl (hd.symm ▸ ht)).2
    omega
  rw [he,map_zero,zero_mul,add_zero] at hl
  exact ⟨hu hl,hz,he⟩

end J2.ElevenThird
