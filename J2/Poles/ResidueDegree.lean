module

public import J2.Poles.PrincipalBound

/-! # Bounding nonzero residue coefficients by the outer corner -/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}
    {m E F n a i c : ℕ} {W : Polynomial K}

theorem Poly.outer_bound (h : Poly P Q m W) (hm : 0 < m) (ht : (slice P m).natDegree = n)
    (hj : Source P Q E F c) (hc : c ≤ E+F) (he : E ≤ n)
    (hp : CornerBound (dir 1 a) P n m) (hi : W.coeff i ≠ 0) :
    E+i ≤ F ∧ n-E ≤ (F-(E+i))*m := by
  have hn : W ≠ 0 := fun he => hi (by rw [he,Polynomial.coeff_zero])
  rw [CornerBound,wt_idx,dir_zero,dir_one,mul_one] at hp
  obtain ⟨z,k,hk,hle,_,hw⟩ := h.direction hm hp (by decide) (by rw [ht,mul_one])
    hn hj (by omega) (by rw [one_mul]; nlinarith) (by
      rw [one_mul,one_mul,sub_mul,mul_comm (a:ℤ)]
      have : 0 ≤ (c:ℤ)*m := by positivity
      omega)
  rw [one_mul,one_mul] at hw
  have h₁ := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) (Int.natCast_nonneg a)
  have h₂ := Polynomial.le_natDegree_of_ne_zero hi
  have h₃ : (n:ℤ)-E ≤ ((F:ℤ)-(E+i))*k := by
    have h₄ := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h₂) (Int.natCast_nonneg k)
    linear_combination hw + h₁ + h₄
  have h₄ : E+i ≤ F := by
    by_contra! hlt
    have := mul_neg_of_neg_of_pos (show (F:ℤ)-(E+i) < 0 by omega) (Int.natCast_pos.mpr hk)
    omega
  refine ⟨h₄,?_⟩
  have hh := h₃.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) (by omega))
  rw [← Nat.cast_add,← Nat.cast_sub h₄,← Nat.cast_sub he,← Nat.cast_mul] at hh
  exact_mod_cast hh

end J2.Residue
