module

public import J2.Seven360.Double.Half
public import J2.MomentOrder.Sharp

/-! # Directional equality for the first moment -/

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

set_option maxHeartbeats 600000 in
theorem half_direction {a b : ℤ} (h : Fraction P (y K^1*Q) 40 A R) (hb : Below P Q 40 1)
    (hp : Bound (axis 1) P 40) (ha : 0 < a) (hba : 0 < a+b)
    (hw : Bound (dir a b) P (48*a+40*b)) (hn : (slice P 40).coeff 48 ≠ 0)
    (hr : (slice R 39).coeff (A.natDegree+50) ≠ 0) (hj : Source P Q 8 12 3)
    (hd : (faceCol (dir a b) (48*a+40*b) P).natDegree = 40)
    (hn' : ∀ z, (faceCol (dir a b) (48*a+40*b) P).rootMultiplicity z ≠ 40) :
    ∃ z : K, z ≠ 0 ∧ (faceCol (dir a b) (48*a+40*b) P).rootMultiplicity z = 20 := by
  have hy := (bound_y K (dir a b)).pow 1
  have hv : Fraction P (y K^1*Q^1) 40 A R := by rwa [pow_one Q]
  obtain ⟨s,U,hF,hq,hR,h'⟩ := hv.dir_product_at (a*↑(12:ℕ)) (along_direction A ha) hw hy (by decide)
  rw [reindex_ypow,pow_one (reindex (dir a b) s 1 Q),Nat.cast_one,one_mul,one_mul,dir_one] at h'
  rw [Nat.cast_one,one_mul,one_mul,dir_one] at hR
  have hE : 0 ≤ 48*a+40*b-a*(↑(8:ℕ)) := by omega
  have h₁ := hj.dir_change (by decide) hw hq hE (sub_nonneg.mpr hF)
  have h₂ := hw.dir_top ha.ne' (by norm_num : (↑(48:ℕ):ℤ)*a+↑(40:ℕ)*b = 48*a+40*b) hn
  rw [slice_coeff] at hr
  have hle := hR _ (MvPolynomial.mem_support_iff.mpr hr)
  rw [wt_dir,idx_left,idx_right] at hle
  let u := (A.natDegree*a+(b+s)-↑(A.natDegree+50:ℕ)*a-39*b).toNat
  have hu : (u:ℤ) = A.natDegree*a+(b+s)-↑(A.natDegree+50:ℕ)*a-39*b :=
    Int.toNat_of_nonneg (by norm_num at hle ⊢; omega)
  have h₃ := hR.dir_entry (i := A.natDegree+50) (u := u) (j := 39) ha.ne'
    (by norm_num at hu ⊢; omega)
  have hb' : border (reindex (dir a b) (48*a+40*b) 1 P) = faceCol (dir a b) (48*a+40*b) P := hw.border_reindex _
  rw [← hb'] at hd hn' ⊢
  refine half_place h' (lower hb (by decide) ha.ne' hw hq) (reindex_y _ hp) h₂
    (h₃.trans_ne hr) h₁ ?_ ?_ ?_ hd hn'
  · rw [Int.toNat_of_nonneg hE]; norm_num; omega
  · omega
  rw [Int.toNat_of_nonneg hE,Int.toNat_of_nonneg (sub_nonneg.mpr hF),hu]
  push_cast
  ring

end Double

end J2.Seven360
