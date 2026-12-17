module

public import J2.RationalMoment.Finite
public import J2.Residue.LinearWeight

/-! # Regularity at the first critical ordinate power -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {A : K[X]} {z : K} {m j d E : ℕ}

/-- A numerator Y^j introduces no pole below the denominator of an
integral reciprocal slope. At equality this still holds when only the
origin can attain multiplicity E, as the numerator vanishes there. -/
theorem Fraction.regular_at_limit (h : Fraction P (y K^j*Q) m A R)
    (hp : Bound (axis 1) P m) (hj : Keller P Q)
    (ha : slice P m ≠ 0) (hr : slice R (m-1) ≠ 0)
    (hd : 0 < d) (hjd : j ≤ d) (hE : 0 < E)
    (he : d*(slice P m).rootMultiplicity z+E = m)
    (hw : Bound (dir (-(d:ℤ)) 1) (translateX z P) E)
    (hl : j = d → ∀ t : K,
      let k := (border (reindex (dir (-(d:ℤ)) 1) E 1 (translateX z P))).rootMultiplicity t
      k ≤ E ∧ (k = E → t = 0)) :
    A.rootMultiplicity z + (slice P m).rootMultiplicity z ≤ (slice R (m-1)).rootMultiplicity z := by
  have h' := h.translate z
  rw [map_mul,map_pow,show translateX z (y K) = y K from subst_y _ _] at h'
  have coeff (U : Plane K) (n : ℕ) (hn : slice U n ≠ 0) :
      (slice (translateX z U) n).coeff ((slice U n).rootMultiplicity z) ≠ 0 := by
    rw [slice_translateX,rootMultiplicity_eq_natTrailingDegree]
    exact fun ht => hn (comp_X_add_C_eq_zero_iff.mp (trailingCoeff_eq_zero.mp ht))
  have hA : Bound (dir (-(d:ℤ)) 1) (along (A.comp (X+C z))) (-(d:ℤ)*A.rootMultiplicity z) := by
    intro i hi
    have h₁ := along_finite A z 0 i hi
    have h₂ := along_bound _ i hi
    rw [wt_axis] at h₂
    rw [wt_dir] at h₁ ⊢
    have hs := mul_le_mul_of_nonneg_left
      (show (A.rootMultiplicity z:ℤ) ≤ i 0 by omega) (Int.natCast_nonneg d)
    rw [mul_comm (i 0:ℤ),neg_mul,neg_mul]
    omega
  have hG : Bound (dir (-(d:ℤ)) 1) (y K^j) j := by
    simpa using (bound_y K (dir (-(d:ℤ)) 1)).pow j
  have he' : (d:ℤ)*(slice P m).rootMultiplicity z+E = m := by exact_mod_cast he
  have hj' : Keller (translateX z P) (translateX z Q) := (translateX_keller z).comp hj
  obtain ⟨t,k,w,hk,ht⟩ := h'.test_pole (hp.translateX_y z) (by omega) hw
    (by omega) (by linear_combination -he') (coeff _ _ ha) hA (coeff _ _ hr) (jac_source hj')
    (by decide) (by omega) (by omega) hG
  simp only [Nat.cast_zero,mul_zero,sub_zero,Int.toNat_natCast] at hk ht
  by_contra! hn
  have hd' := mul_le_mul_of_nonneg_left
    (show (((slice R (m-1)).rootMultiplicity z:ℤ)+1) ≤
      (A.rootMultiplicity z:ℤ)+(slice P m).rootMultiplicity z by omega) (Int.natCast_nonneg d)
  have hw' : w ≤ 1+(j:ℤ)-d := by
    linear_combination ht + hd' + he'
  have hb := hk.weight
  have hw₁ : 0 < w := by
    by_contra! hh
    have := hb.trans (mul_nonpos_of_nonpos_of_nonneg hh (Int.natCast_nonneg k))
    omega
  have heq : j = d := by omega
  have h₁ := hl heq t
  dsimp only at h₁
  rw [hk.order] at h₁
  rw [show w = 1 by omega,one_mul] at hb
  apply hk.exclude_equal hE (by rw [show w = 1 by omega,one_mul]; omega)
  have hy := reindex_ypow K (dir (-(d:ℤ)) 1) j
  simp only [dir_one,mul_one] at hy
  rw [hy,map_pow,border_y,eval_pow,eval_X,h₁.2 (by omega),zero_pow (by omega)]

end J2.Residue
