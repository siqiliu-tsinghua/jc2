module

public import J2.LightEight.Factors
public import J2.DoubleSeven.Centered

/-! # Reading the simple residue and trimming by powers of a translated variable -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin

theorem at_both (h₀ : F.eval 0 = 0) (h₁ : F.eval 1 = 0) : span K ∣ F := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show F.IsRoot 0 from h₀)
  simp only [map_zero,sub_zero] at hq
  rw [hq,eval_mul,eval_X,one_mul] at h₁
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (show q.IsRoot 1 from h₁)
  exact ⟨r,by rw [hq,hr,map_one,span,mul_assoc]⟩

theorem residue_one (F : K[X]) : rho 1 F = F.eval 1-F.eval 0 := by
  have hh : span K^1 ∣ F-ends F := by
    rw [pow_one]
    apply at_both <;> simp [ends,chord]
  rw [rho_congr hh,rho_low (by unfold ends chord; compute_degree; decide)]
  norm_num [ends,chord,sub_mul,mul_sub,coeff_sub,coeff_add]
  ring

theorem trimAt {n : ℕ} (hd : F.natDegree < 2*k) (ht : n+j+1 = 2*k)
    (h : ∀ i < j, rho k ((X-C w)^i*F) = 0) : F.natDegree ≤ n := by
  by_cases hf : F = 0
  · simp [hf]
  by_contra! hh
  let i := 2*k-1-F.natDegree
  have he : i+F.natDegree = 2*k-1 := by unfold i; omega
  have hv := h i (by unfold i; omega)
  have hp := (monic_X_sub_C w).pow i
  have hdeg : ((X-C w)^i*F).natDegree = 2*k-1 := by
    rw [natDegree_mul hp.ne_zero hf,natDegree_pow,natDegree_X_sub_C,mul_one,he]
  rw [rho_low (by omega),← hdeg,coeff_natDegree] at hv
  exact (leadingCoeff_ne_zero.mpr (mul_ne_zero hp.ne_zero hf)) hv

theorem short_of_shift {n : ℕ} (hd : ((X-C w)^i*F).natDegree ≤ i+n) : F.natDegree ≤ n := by
  by_cases hf : F = 0
  · simp [hf]
  rw [natDegree_mul ((monic_X_sub_C w).pow i).ne_zero hf,natDegree_pow,natDegree_X_sub_C] at hd
  omega

theorem span_degree_le {n : ℕ} (hd : (span K*F).natDegree ≤ 2+n) : F.natDegree ≤ n := by
  by_cases hf : F = 0
  · simp [hf]
  rw [natDegree_mul span_monic.ne_zero hf,span_degree] at hd
  omega

end J2.LightEight
