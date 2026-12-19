module

public import J2.ThreeEightyFour.AtlasFlipRules
public import J2.ThreeEightyFour.AtlasBand
import J2.Local.Border

/-! # The two leading forms after degree reversal -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

theorem flip_total (hp : Bound (dir 1 1) P A) :
    band (dir 1 1) A (flip A P) = border P := by
  exact ((flip_bound hp).border_reindex 1).symm.trans (congrArg border (flip_flip hp))

theorem flip_axis_bound (hp : Bound (dir 1 1) P A) (hq : Bound hor P B)
    (he : u = A+B) : Bound (axis 0) (flip A P) u := by
  intro m hm
  obtain ⟨t,ht,rfl⟩ := reindex_hit hm
  rw [wt_axis,idx_left,Int.toNat_of_nonneg (sub_nonneg.mpr (hp t ht)),wt_dir]
  have hh := hq t ht
  rw [wt_inward] at hh
  omega

theorem flip_axis (hp : Bound (dir 1 1) P A) (hq : Bound hor P B) (he : u = A+B) :
    band (axis 0) u (flip A P) = band hor B P := by
  have hh : reindex (axis 0) u 1 (flip A P) = reindex hor B 1 P := by
    rw [flip,P.as_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [reindex_monomial,reindex_monomial,reindex_monomial,wt_axis,idx_left,idx_right,
      Int.toNat_of_nonneg (sub_nonneg.mpr (hp t ht)),wt_dir,wt_inward]
    congr 3
    omega
  exact ((flip_axis_bound hp hq he).border_reindex 1).symm.trans
    ((congrArg border hh).trans (hq.border_reindex 1))

theorem match_band {ω : Weight} (hw : ω 0 ≠ 0) (hh : IsWeightedHomogeneous ω Q A)
    (he : band ω A P = col Q) : face ω A P = Q :=
  profile_injective (homogeneous_face _ _ _) hh (by decide : (1:Fin 2) ≠ 0) hw he

end J2.ThreeEightyFour.Atlas
