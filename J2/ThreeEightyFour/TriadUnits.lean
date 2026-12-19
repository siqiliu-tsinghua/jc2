module

public import J2.ThreeEightyFour.TriadMatching

/-! # Coprimality of the cubic and the horizontal divisor -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

variable {p q : Place K}

omit [CharZero K] in
theorem Chart.coprime (h : Chart b u f g p q) :
    IsCoprime (along (base b)) (cubic b u f g) := by
  have hh : IsCoprime (base b) g := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
    intro a
    change (base b).eval a ≠ 0 ∨ g.eval a ≠ 0
    by_cases ha : a = 0
    · exact Or.inr (ha.symm ▸ h.eval_L)
    by_cases hb : a = b
    · exact Or.inr (hb.symm ▸ h.eval_R)
    exact Or.inl (by simp [base,ha,sub_ne_zero.mpr hb])
  have hc := (hh.map along.toRingHom).neg_right.add_mul_left_right
    (along (base b)*W b f^3+MvPolynomial.C u*W b f)
  change IsCoprime (along (base b)) (-along g+along (base b)*_) at hc
  convert hc using 1
  unfold cubic
  ring

omit [CharZero K] [IsAlgClosed K]

theorem cp_scalar (P : Plane K) (hc : c ≠ 0) : IsCoprime P (MvPolynomial.C c) := by
  refine ⟨0,MvPolynomial.C c⁻¹,?_⟩
  rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ hc,map_one]

theorem D_ne (b : K) : along (base b) ≠ 0 := along_ne (base_monic b).ne_zero

theorem along_dvd (h : along A ∣ along B) : A ∣ B := by
  obtain ⟨R,hr⟩ := h
  have ht := congrArg (fun S => slice S 0) hr
  simp only [slice_along_mul,slice_along,↓reduceIte] at ht
  exact ⟨_,ht⟩

theorem D_short (h : along (base b) ∣ along A) (ha : A.natDegree ≤ 1) : A = 0 := by
  by_contra hn
  have ht := natDegree_le_of_dvd (along_dvd h) hn
  rw [base_degree] at ht
  omega

theorem D_scalar (h : along (base b) ∣ MvPolynomial.C c) : c = 0 := by
  rw [← along_C] at h
  exact C_eq_zero.mp (D_short h (by simp))

theorem W_long (h : along (base b)^2 ∣ W b f) (ha : f.natDegree ≤ 2) : f = 0 := by
  rw [W,map_pow,dvd_sub_right (dvd_mul_right _ _),← map_pow] at h
  by_contra hn
  have ht := natDegree_le_of_dvd (along_dvd h) hn
  rw [natDegree_pow,base_degree] at ht
  omega

theorem linear_unique (hb : b ≠ 0) (ha : A.natDegree ≤ 1) (he : B.natDegree ≤ 1)
    (h₀ : A.eval 0 = B.eval 0) (h₁ : A.eval b = B.eval b) : A = B := by
  apply sub_eq_zero.mp
  apply D_short (b := b) _ (natDegree_sub_le _ _ |>.trans (max_le ha he))
  apply _root_.map_dvd
  rw [← pow_one (base b)]
  apply both hb
  · simpa [X_dvd_iff,coeff_zero_eq_eval_zero] using sub_eq_zero.mpr h₀
  · simpa [X_dvd_iff,coeff_zero_eq_eval_zero,eval_comp] using sub_eq_zero.mpr h₁

end J2.ThreeEightyFour.Triad
