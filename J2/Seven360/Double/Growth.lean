module

public import J2.Seven360.Double.Width

/-! # A simultaneous degree estimate for the rational moment numerators -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open MomentOrder Moment

theorem growth (h : Fraction P (y K^j*Q) 40 A R)
    (hp : Bound (axis 1) P 40) (hw : Bound (dir 1 (-1)) P 8)
    (ht : (slice P 40).natDegree = 48)
    (hr : (slice R 39).coeff i ≠ 0) (hj : Source P Q 8 12 3) :
    i+j ≤ A.natDegree+51 := by
  have hn : (slice P 40).coeff 48 ≠ 0 := by
    rw [← ht,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun h => by simp [h] at ht)
  have hy := (bound_y K (dir 1 (-1))).pow j
  have hv : Fraction P (y K^j*Q^1) 40 A R := by rwa [pow_one Q]
  obtain ⟨s,U,hF,hq,hR,h'⟩ := hv.dir_product_at (1*↑(12:ℕ)) (along_degree le_rfl _) hw hy (by decide)
  rw [reindex_ypow,pow_one (reindex (dir 1 (-1)) s 1 Q),Nat.cast_one,one_mul,dir_one] at h'
  rw [Nat.cast_one,one_mul,dir_one] at hR
  have h₁ := hj.dir_change (by decide) hw hq (by decide) (sub_nonneg.mpr hF)
  have h₂ := hw.dir_top (by decide) (by decide : (↑(48:ℕ):ℤ)*1+↑(40:ℕ)*(-1) = 8) hn
  rw [slice_coeff] at hr
  have hle := hR _ (MvPolynomial.mem_support_iff.mpr hr)
  rw [wt_dir,idx_left,idx_right] at hle
  let u := ((A.natDegree:ℤ)-j+s-i+39).toNat
  have hu : (u:ℤ) = (A.natDegree:ℤ)-j+s-i+39 :=
    Int.toNat_of_nonneg (by norm_num at hle ⊢; omega)
  have h₃ := hR.dir_entry (i := i) (u := u) (j := 39) (by decide)
    (by norm_num at hu ⊢; omega)
  obtain ⟨B,W,l,N,hg,hli,hN,he⟩ := h'.nonzero_piece (reindex_y _ hp)
    (by decide) h₂ (h₃.trans_ne hr) 0
  obtain ⟨z,k,D,V,hk,_,_,hg',hD,hV⟩ := hg.pole (by decide) (by omega) he
  have ht₀ := Ratio.weight hg' hk hD hN hV
    (((ratio_of_source h₁).multiply _).centered z) (by norm_num)
  norm_num at ht₀
  have hh := nonneg_of_mul_nonneg_left ht₀ (Int.natCast_pos.mpr hk)
  omega

end Double

end J2.Seven360
