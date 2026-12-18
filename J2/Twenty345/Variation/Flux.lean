module

public import J2.GD.Positive.Theta
public import J2.Residue.NextAmplitude

/-! # The two infinitesimal variations of a terminal (6,9) pair -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {A B p q W : K[X]}
  {J u v a b c z : K} {P Q U V G H R : Plane K} {m i n : ℕ}

theorem split (hA : A.natDegree = 6) (hef : 2*B.natDegree = m*6) (hr : 1 < m) (hi : i ≤ 1)
    (h : (theta m 2 A W).natDegree ≤ 6+i)
    (hb : (theta m 2 A B).natDegree ≤ 6+i) :
    ∃ L : K[X], ∃ b : K, L.natDegree ≤ i ∧ W = L+C b*B := by
  have hw : W.natDegree ≤ B.natDegree := by
    by_contra! hn
    have ha := ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)
    have he := ne_zero_of_natDegree_gt (by omega : 0 < W.natDegree)
    have hs := (theta_degree (m := m) (n := 2) ha he (by rw [hA];omega)).2
    omega
  let b := W.coeff B.natDegree / B.leadingCoeff
  have hB := ne_zero_of_natDegree_gt (by omega : 0 < B.natDegree)
  let L := W-C b*B
  have hc : L.natDegree < B.natDegree := by
    refine GD.degree_drop ((natDegree_sub_le ..).trans (max_le hw (natDegree_C_mul_le ..))) ?_
      (by omega)
    rw [coeff_sub,coeff_C_mul,coeff_natDegree,sub_eq_zero,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hB)]
  refine ⟨L,b,?_,by unfold L;ring⟩
  by_contra! hn
  have ha := ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)
  have he := ne_zero_of_natDegree_gt (by omega : 0 < L.natDegree)
  have hs := (theta_degree (m := m) (n := 2) ha he (by rw [hA];omega)).2
  have hl : (theta m 2 A L).natDegree ≤ 6+i := by
    unfold L
    rw [theta_sub,theta_scale]
    exact (natDegree_sub_le ..).trans (max_le h ((natDegree_C_mul_le ..).trans hb))
  omega

omit [CharZero K] in
theorem flux (hj : 2*A*derivative B-3*derivative A*B = C J) (hn : J ≠ 0)
    (h : ((m:K[X])-3)*p*derivative B-3*derivative p*B+
      2*A*derivative q-((m:K[X])-2)*derivative A*q = 0) :
    ∃ Z : K[X], (m:K[X])*p = 2*A*derivative Z-m*derivative A*Z ∧
      (m:K[X])*q = 3*B*derivative Z-m*derivative B*Z := by
  let W := 3*B*p-2*A*q
  refine ⟨C J⁻¹*W,?_,?_⟩
  · apply mul_left_cancel₀ (C_ne_zero.mpr hn)
    simp only [derivative_C_mul]
    have h₁ : C J*C J⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hn,map_one]
    have h₂ : C J*(m*p) = 2*A*derivative W-m*derivative A*W := by
      simp only [W,derivative_sub,derivative_mul,derivative_ofNat]
      linear_combination -m*p*hj + 2*A*h
    linear_combination h₂ - (2*A*derivative W-m*derivative A*W)*h₁
  · apply mul_left_cancel₀ (C_ne_zero.mpr hn)
    simp only [derivative_C_mul]
    have h₁ : C J*C J⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hn,map_one]
    have h₂ : C J*(m*q) = 3*B*derivative W-m*derivative B*W := by
      simp only [W,derivative_sub,derivative_mul,derivative_ofNat]
      linear_combination -m*q*hj + 3*B*h
    linear_combination h₂ - (3*B*derivative W-m*derivative B*W)*h₁

end J2.Twenty345.Variation
