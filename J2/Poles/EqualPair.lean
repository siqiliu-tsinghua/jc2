module

public import J2.Poles.Factors

/-! # Two roots of equal multiplicity exhaust the column -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] {f : Polynomial K} {m : ℕ}

theorem equal_pair (hf : f.Monic) (hd : f.natDegree = m+m) (hm : 0 < m)
    (hs : ∀ z, 0 < f.rootMultiplicity z → f.rootMultiplicity z = m) :
    ∃ z w, z ≠ w ∧ f.rootMultiplicity z = m ∧ f.rootMultiplicity w = m ∧
      f = (X-C z)^m*(X-C w)^m := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f (by
    rw [degree_eq_natDegree hf.ne_zero,hd]; simp [hm.ne'])
  have h₁ := hs z ((rootMultiplicity_pos hf.ne_zero).mpr hz)
  obtain ⟨g,he,hg⟩ := order_factor hf.ne_zero z
  rw [h₁] at he
  have hn : g ≠ 0 := by rintro rfl; exact hg eval_zero
  have hd' := hd
  rw [he,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hn,
    natDegree_pow,natDegree_X_sub_C,mul_one] at hd
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root g (by
    rw [degree_eq_natDegree hn]; simp [show g.natDegree ≠ 0 by omega])
  have hne : z ≠ w := by rintro rfl; exact hg hw
  have h₂ := hs w ((rootMultiplicity_pos hf.ne_zero).mpr (by rw [IsRoot,he,eval_mul,hw,mul_zero]))
  exact ⟨z,w,hne,h₁,h₂,pair_roots hf hd' h₁ h₂ hne⟩

end J2.Poles
