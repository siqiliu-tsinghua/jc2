module

public import J2.RationalMoment.Sharp
public import J2.Residue.Half
public import J2.Residue.TiltedMoment

/-! # Regularity for moments below the horizontal height ratio -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {A : K[X]} {z : K} {m j d E : ℕ}

/-- Along a reciprocal integral slope, the zero root absorbs the extra
ordinate powers. The other roots are controlled by their multiplicities. -/
theorem Fraction.regular_below_ratio {t e : ℕ} (h : Fraction P (y K^j*Q) m A R)
    (hp : Bound (axis 1) P m) (hj : Keller P Q)
    (ha : slice P m ≠ 0) (hr : slice R (m-1) ≠ 0)
    (hd : 0 < d) (hj' : j+1 < t) (hE : 0 < E)
    (he : d*(slice P m).rootMultiplicity z+E = m)
    (hw : Bound (dir (-(d:ℤ)) 1) (translateX z P) E)
    (hz : (border (reindex (dir (-(d:ℤ)) 1) E 1 (translateX z P))).rootMultiplicity 0 = E)
    (ht : ∀ a : K, a ≠ 0 →
      (border (reindex (dir (-(d:ℤ)) 1) E 1 (translateX z P))).rootMultiplicity a ≤ e)
    (he' : E+d*e = t*e) (he₀ : 0 < e) :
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
  have heq : (d:ℤ)*(slice P m).rootMultiplicity z+E = m := by exact_mod_cast he
  have hjac : Keller (translateX z P) (translateX z Q) := (translateX_keller z).comp hj
  rw [← pow_one (translateX z Q)] at h'
  obtain ⟨V,B,W,l,N,F,hv,hs,hi,hn,hb⟩ := h'.weighted_direction (hp.translateX_y z)
    (by omega) hw (by omega) (by linear_combination -heq) (coeff _ _ ha) hA
    (coeff _ _ hr) hjac (by omega) hG (by decide)
  have hy := reindex_ypow K (dir (-(d:ℤ)) 1) j
  simp only [dir_one,mul_one] at hy
  rw [hy,pow_one] at hv
  simp only [Int.toNat_natCast,mul_one] at hs hi hb
  have hu : Bound (inward 1 1) (reindex (dir (-(d:ℤ)) 1) E 1 (translateX z P)) (-(E:ℤ)) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := reindex_hit hi
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hw k hk)),wt_dir]
    have := mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg (k 0))
    linear_combination this
  by_contra! hlt
  have hd' := mul_le_mul_of_nonneg_left
    (show (((slice R (m-1)).rootMultiplicity z:ℤ)+1) ≤
      (A.rootMultiplicity z:ℤ)+(slice P m).rootMultiplicity z by omega) (Int.natCast_nonneg d)
  apply hn
  exact hv.small_moment (by omega) hi hs (by omega) hu (.inr ⟨hz,ht⟩) he₀ he' hj' hd
    (by rw [← Nat.cast_le (α := ℤ)]; push_cast; linear_combination hb + hd' + heq)

end J2.Residue
