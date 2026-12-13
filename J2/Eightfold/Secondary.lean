module

public import J2.Eightfold.Multiplicity
public import J2.GD.Flux.Transport

/-! # Two high coefficients at each additional eightfold center -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Light
open Polynomial Residue NinetyNine.Eight Double.Cubic

variable {K : Type*} [Field K] {P U S T L : Plane K} {G : Polynomial K} {F : Family K}
  {z c : K}

theorem reverse_dvd (hp : Bound (axis 0) P 6)
    (hz : Bound (inward 1 3) (center z P) (-16)) (j : ℕ) (hj : j ≤ 6) :
    (X-C z)^(3*j-2) ∣ slice (revX 6 P) j := by
  have hs : slice (revX 6 P) j = coeffX P (6-j) := by
    ext i
    rw [slice_coeff,revX_entry hp hj,coeffX_coeff]
  have hd : X^(3*j-2) ∣ coeffX (center z P) (6-j) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeffX_coeff]
    by_contra hn
    have hh := hz _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at hh
    omega
  obtain ⟨R,hR⟩ := hd
  rw [coeffX_center] at hR
  have he := congrArg (fun p : Polynomial K => p.comp (X-C z)) hR
  simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at he
  rw [hs]
  exact ⟨_,he⟩

theorem scaled_dvd (hu : Scaled (revX 6 P) U 2 F) (hp : Bound (axis 0) P 6)
    (hz : Bound (inward 1 3) (center z P) (-16)) (ho : F.poly.rootMultiplicity z = 8)
    (j : ℕ) (hj : j ≤ 5) (hl : 0 < j) : (X-C z)^(13*(6-j)) ∣ slice U j := by
  by_cases hn : slice U j = 0
  · rw [hn]; exact dvd_zero _
  have he : r F^j*slice U j = s F^2*slice (revX 6 P) j := by
    rw [← slice_scaleY,hu.eqn,← map_pow,slice_along_mul]
  have hm := mul_ne_zero (pow_ne_zero j (rn F)) hn
  have ht : s F^2*slice (revX 6 P) j ≠ 0 := he ▸ hm
  have hd := (le_rootMultiplicity_iff (right_ne_zero_of_mul ht)).mpr (reverse_dvd hp hz j (by omega))
  have h₀ : z ≠ 0 := F.nonzero ((rootMultiplicity_pos F.ne).mp (by omega))
  have hx := rootMultiplicity_eq_zero (show ¬(X:Polynomial K).IsRoot z by simpa [IsRoot] using h₀)
  have h₁ : (r F).rootMultiplicity z = 16 := by
    rw [r,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ F.ne)),
      order_pow X_ne_zero,order_pow F.ne,ho,hx]
  have h₂ : (s F).rootMultiplicity z = 40 := by
    rw [s,rootMultiplicity_mul (mul_ne_zero X_ne_zero (pow_ne_zero _ F.ne)),order_pow F.ne,ho,hx]
  have hh := congrArg (rootMultiplicity z) he
  rw [rootMultiplicity_mul hm,rootMultiplicity_mul ht,order_pow (rn F),order_pow (sn F),h₁,h₂] at hh
  rw [← le_rootMultiplicity_iff hn]
  omega

theorem high_coeff (h : Base S T L)
    (hx : plus G (S^2+MvPolynomial.C (2:K)*T) = U+MvPolynomial.C c*along (s F)^2) :
    slice U 5 = 6*G ∧ slice U 4 = 15*G^2+2*slice S 1 := by
  rw [map_add,map_pow,map_mul,show plus G (MvPolynomial.C (2:K)) = MvPolynomial.C 2 from subst_C _ _ _,sq,← map_pow along] at hx
  have h4 := congrArg (fun p => slice p 4) hx
  have h5 := congrArg (fun p => slice p 5) hx
  simp only [slice_add,slice_scale] at h4 h5
  simp only [slice_add,slice_mul,s_poly h,t_poly h,Finset.sum_range_succ,
    Finset.sum_range_zero,slice_along,slice_y_pow] at h4 h5
  norm_num [map_ofNat] at h4 h5
  constructor
  · linear_combination -h5
  · linear_combination -h4

theorem second_center [CharZero K] (hu : Scaled (revX 6 P) U 2 F) (hp : Bound (axis 0) P 6)
    (hz : Bound (inward 1 3) (center z P) (-16)) (ho : F.poly.rootMultiplicity z = 8)
    (h : Base S T L) (hx : plus G (S^2+MvPolynomial.C (2:K)*T) =
      U+MvPolynomial.C c*along (s F)^2) : (X-C z)^26 ∣ slice S 1 := by
  obtain ⟨h5,h4⟩ := high_coeff h hx
  have hu5 := scaled_dvd hu hp hz ho 5 (by decide) (by decide)
  have hu4 := scaled_dvd hu hp hz ho 4 (by decide) (by decide)
  rw [h5,(show IsUnit (6:Polynomial K) from nat_unit (by decide : 0 < 6)).dvd_mul_left] at hu5
  have hd : (X-C z)^26 ∣ 15*G^2 := by
    rw [show (26:ℕ) = 13*2 from rfl,pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu5 2) _
  rw [h4] at hu4
  exact (nat_unit (K := K) (by decide : 0 < 2)).dvd_mul_left.mp ((dvd_add_right hd).mp hu4)

end J2.Eightfold.Light
