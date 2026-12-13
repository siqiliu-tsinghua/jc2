module

public import J2.QuadraticCubic.Tangent

/-! # A nonconstant common factor on the highest diagonal is impossible -/

@[expose] public section
noncomputable section
namespace J2.QuadraticCubic
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {n k i j : ℕ} {A b c B e f g : Polynomial K}
  {J p a d : K}

theorem diagonal (h : Bound (dir 1 1) P n) (he : i+j = n)
    (hn : entry P i j ≠ 0) : (coeffX P i).natDegree = j := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rwa [coeffX_coeff])
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  rw [coeffX_coeff]
  by_contra ht
  have hh := h _ (MvPolynomial.mem_support_iff.mpr ht)
  rw [wt_dir,idx_left,idx_right] at hh
  omega

theorem square (hf : f ≠ 0) (hk : f.rootMultiplicity 0 = k) (hd : f.natDegree = k+1) :
    ∃ a d : K, a ≠ 0 ∧ d ≠ 0 ∧ (f^2).coeff (k*2) = a^2 ∧
      (f^2).coeff (k*2+1) = 2*a*d ∧ (f^2).coeff (k*2+2) = d^2 := by
  obtain ⟨s,hs,hn⟩ := order_factor hf 0
  rw [hk,map_zero,sub_zero] at hs
  have ht := right_ne_zero_of_mul (hs.symm.trans_ne hf)
  rw [hs,natDegree_mul (pow_ne_zero _ X_ne_zero) ht,natDegree_X_pow] at hd
  have hu : s.natDegree = 1 := by omega
  have hz : s.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨s.coeff 0,s.coeff 1,by rwa [coeff_zero_eq_eval_zero],
    by rw [← hu,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ht,?_⟩
  rw [hs,mul_pow,← pow_mul,coeff_X_pow_mul',coeff_X_pow_mul',coeff_X_pow_mul']
  simp only [le_refl,ite_true,Nat.le_add_right,Nat.add_sub_cancel_left,Nat.sub_self,pow_two,
    coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => s.coeff i*s.coeff j)]
  norm_num [Finset.sum_range_succ,hz]
  ring

theorem Rows.no_square [CharZero K] [IsAlgClosed K] (h : Rows A b c B e f g J)
    (hn : 0 < n) (hA : A.natDegree = n) (hb : b.natDegree = n+1) (hc : c.natDegree = n+2)
    (hp : p ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0)
    (h₀ : A.coeff n = p*a^2) (h₁ : b.coeff (n+1) = p*(2*a*d)) (h₂ : c.coeff (n+2) = p*d^2) :
    False := by
  obtain ⟨u,_,he,hf⟩ := h.rigidity (by omega) (by omega)
  have h₃ := congrArg (fun v : Polynomial K => v.coeff (n+1)) he
  have h₄ := congrArg (fun v : Polynomial K => v.coeff n) hf
  rw [coeff_derivative,coeff_C_mul,h₁,h₂] at h₃
  rw [coeff_derivative,mul_assoc,coeff_ofNat_mul,coeff_C_mul,h₀,h₁] at h₄
  push_cast at h₃ h₄
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hp) ha)
    (pow_ne_zero 2 hd) (by linear_combination d*h₄-a*h₃)

end J2.QuadraticCubic
