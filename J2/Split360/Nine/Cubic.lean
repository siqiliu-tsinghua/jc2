module

public import J2.Split360.Nine.Jet

/-! # The quadratic denominator in the third ramified row -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}
open GD (Agree)


theorem quotient_rows (hf : f.eval 0=1) (ha : Agree 18 s (f^5))
    (h₁ : Agree 18 (3*s^2*A) (f^12*p))
    (h₂ : Agree 18 (3*s^2*D+3*s*A^2) (f^9*q)) :
    Agree 18 (3*A) (f^2*p) ∧ Agree 18 (f*(9*D)) (3*q-p^2) := by
  have h : Agree 18 (3*A) (f^2*p) := by
    apply agree_cancel (f:=f^10) (by simp [hf])
    have hz := ((GD.Agree.refl 3).mul (ha.symm.pow 2)).mul (GD.Agree.refl A)
    convert hz.trans h₁ using 1 <;> ring
  refine ⟨h,?_⟩
  have he := (((GD.Agree.refl 3).mul (ha.symm.pow 2)).mul (GD.Agree.refl D)).add
    (((GD.Agree.refl 3).mul ha.symm).mul (GD.Agree.refl (A^2)))
  have ht := (GD.Agree.refl 3).mul (he.trans h₂)
  have hu := (GD.Agree.refl (f^5)).mul (h.pow 2)
  apply agree_cancel (f:=f^9) (by simp [hf])
  convert ht.sub hu using 1 <;> ring

theorem Angle.quotient [CharZero K] (h : Angle P b) :
    (∀ j : ℕ, 11 ≤ j → j < 18 → (rowAt 3 P 1).coeff j=0) ∧
    ∃ Z : K[X], Z.natDegree ≤ 12 ∧ Z.eval b⁻¹ ≠ 0 ∧
      Agree 18 (quad b*(9*rowAt 3 P 2)) Z := by
  obtain ⟨p,q,hp,hd,hq,he,ht⟩ := h.reversed
  obtain ⟨ha,h₁,h₂⟩ := h.cubic
  rw [hp] at h₁
  rw [hq] at h₂
  obtain ⟨hr,hz⟩ := quotient_rows (by simp [quad] : (quad b).eval 0=1) ha h₁ h₂
  refine ⟨?_,3*q-p^2,?_,?_,hz⟩
  · intro j hj hn
    have hs : (quad b^2*p).natDegree ≤ 10 := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow]
      have := quad_degree b
      omega
    have hu := hr.coeff hn
    rw [coeff_ofNat_mul,coeff_eq_zero_of_natDegree_lt (by omega : (quad b^2*p).natDegree < j)] at hu
    exact (mul_eq_zero.mp hu).resolve_left (by norm_num)
  · refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by simpa)
    rw [natDegree_pow]
    omega
  rw [eval_sub,eval_mul,eval_ofNat,eval_pow]
  exact sub_ne_zero.mpr ht

theorem Angle.vanish [CharZero K] (h : Angle P b) (hj : 11 ≤ j) (hn : j < 18) :
    (term 3 30 P j).coeff 0=0 ∧ (term 3 30 P j).coeff 1=0 := by
  rw [← rowAt_entry,← rowAt_entry,h.cubic.1.coeff hn]
  refine ⟨coeff_eq_zero_of_natDegree_lt ?_,h.quotient.1 j hj hn⟩
  rw [natDegree_pow]
  have := quad_degree b
  omega

end J2.Split360.Nine
