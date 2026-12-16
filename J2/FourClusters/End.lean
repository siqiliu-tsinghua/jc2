module

public import J2.FourClusters.Lowest

/-! # The weighted intersection equation contradicts both terminal angle laws -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V W : Plane K}
  {J u v w a b c d e l r s t z : K} {f g : K[X]} {i j n m : ℕ}

open GD (Agree)

variable {G : Quart K} {A B : Cubic K}

variable {p q k o : K}

variable [CharZero K]

theorem Pair.contradiction (h : Pair J l a b k o)
    (hr : 3*(a-b)*(2*k-o)-7*(k-o)*a = 0) : False := by
  let z := -a/(3*b)
  have hb := mul_ne_zero (by norm_num : (3:K) ≠ 0) h.outside
  have hz : -a = 3*b*z := (mul_div_cancel₀ _ hb).symm
  have hv : z*k = o := by
    apply mul_left_cancel₀ hb
    linear_combination -k*hz-h.scale
  have hk := right_ne_zero_of_mul (hv.trans_ne h.other)
  apply (h.ratio hz).contact
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (6:K) ≠ 0) h.outside) hk)
  linear_combination -hr-h.scale-4*o*hz+6*b*(2*z-1)*hv

theorem Aligned.exclude (h : Aligned G A B l J) : False := by
  apply h.pair.contradiction
  unfold Cubic.outer
  linear_combination l*h.row

theorem Data.exclude [IsAlgClosed K] (h : Data P Q f J) : False := by
  obtain ⟨_,_,_,_,_,hf⟩ := h.frame
  obtain ⟨_,_,_,ha⟩ := hf.aligned
  exact ha.exclude

end J2.FourClusters
