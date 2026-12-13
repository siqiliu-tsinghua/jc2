module

public import J2.Trace.Center
public import J2.Residue.Regular
public import J2.Light.Inverse

/-! # The resonant coefficient of a source primitive on a regular arc -/

@[expose] public section
noncomputable section
namespace J2.Trace
open MvPolynomial Light

variable {K : Type*} [Field K] {P Q S V W : Plane K} {E F a : ℕ} {T : Polynomial K}

theorem translate_primitive (hs : pderiv 1 S = P*pderiv 1 Q)
    (ht : radial (E+F:ℤ) S - P*radial F Q - W = along T) (V : Plane K) :
    radial (E+F:ℤ) (subst (x K) V S) - subst (x K) V P*radial F (subst (x K) V Q) -
      subst (x K) V W = along T := by
  have he := congrArg (subst (x K) V) ht
  rw [map_sub,map_sub,map_mul,subst_along] at he
  rw [radial_subst_y,radial_subst_y,hs,map_mul]
  linear_combination he

theorem regular_resonance [CharZero K] (hj : localJac E F P Q = pderiv 1 W)
    (hp : Bound (axis 0) P E) (hq : Bound (axis 0) Q F)
    (h₁ : Deep a E (subst (x K) V P)) (h₂ : Deep a F (subst (x K) V Q)) :
    (slice (subst (x K) V W) 0).coeff (E+F) = (slice W 0).coeff (E+F) := by
  obtain ⟨S,hS,T,hT⟩ := primitive_of_derivative hj
  apply neg_injective
  rw [← primitive_row hT,← primitive_row (translate_primitive hS hT V)]
  · intro i j he hi
    rw [slice_coeff,slice_coeff]
    rcases lt_or_gt_of_ne hi with hi|hi
    · left
      by_contra hn
      have hh := h₁ _ (mem_support_iff.mpr hn)
      rw [wt_inward,idx_left,idx_right,Nat.cast_zero,mul_zero] at hh
      omega
    · right
      by_contra hn
      have hh := h₂ _ (mem_support_iff.mpr hn)
      rw [wt_inward,idx_left,idx_right,Nat.cast_zero,mul_zero] at hh
      omega
  · intro i j he hi
    rw [slice_coeff,slice_coeff]
    rcases lt_or_gt_of_ne hi with hi|hi
    · right
      by_contra hn
      have hh := hq _ (mem_support_iff.mpr hn)
      rw [wt_axis,idx_left] at hh
      omega
    · left
      by_contra hn
      have hh := hp _ (mem_support_iff.mpr hn)
      rw [wt_axis,idx_left] at hh
      omega

end J2.Trace
