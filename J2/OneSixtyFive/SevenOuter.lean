module

public import J2.Poles.Lower
public import J2.OneSixtyFive.Quotients

/-! # A nonzero sixth coefficient gives the diagonal estimate -/

@[expose] public section
noncomputable section
namespace J2.OneSixtyFive.Seven
open Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {f : Polynomial K} {J : K}
  {l : ℕ}

structure Ready (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop extends Data P Q R f J where
  pole : entry R 6 26 ≠ 0

namespace Ready
variable (h : Ready P Q R f J)
include h

theorem vertex : idx 0 27 ∈ P.support := by
  have hh := h.table.monic.border_top
  rw [border_coeff] at hh
  exact MvPolynomial.mem_support_iff.mpr (hh.trans_ne one_ne_zero)

open MvPolynomial in
theorem shear (hl : 0 < l) (hu : l ≤ 4) (z : K) :
    ∃ R', Ready (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) R' f J := by
  have ht := h.table.shear hu z
  refine ⟨_,⟨⟨ht,h.monic,h.deg,h.root,h.clock,?_,?_,h.jn,?_⟩,?_⟩⟩
  · rw [border_shear P hl,h.first]
  · rw [border_shear Q hl,h.second]
  · rw [localJac_subst_y,h.equation]; simp [shiftY,x,y]
  · exact (Residue.Low.shear_entry (m := 27) h.table.low (by decide) l 6 z).trans_ne h.pole

open Polynomial in
theorem tall : Tall P 9 2 (f^3) := by
  have hn := pow_ne_zero 3 h.monic.ne_zero
  have hd : (f^3).natDegree = 27 := by rw [natDegree_pow,h.deg]
  have ht : (f^3).rootMultiplicity 0 = 21 := by rw [order_pow h.monic.ne_zero,h.root]
  refine ⟨by decide,by decide,layer_border h.first hn _,?_,by rw [hd]; decide⟩
  intro z hz
  rw [hd] at hz
  obtain ⟨c,hc,he⟩ := full_multiplicity hn hd hz
  by_cases h₀ : z = 0
  · rw [h₀,ht] at hz; contradiction
  have hh := (rootMultiplicity_pos hn).mp (show 0 < (f^3).rootMultiplicity 0 by omega)
  rw [IsRoot,he,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,zero_sub] at hh
  exact mul_ne_zero hc (pow_ne_zero _ (neg_ne_zero.mpr h₀)) hh

variable [CharZero K] [IsAlgClosed K]

theorem outer : Guides P 9 Q 15 15 ∧
    ∀ ⦃w A⦄, 0 < w 1 → w 0 ≠ 0 → w 0*9 < A → Top w P A →
      ∀ z : K, 9 ∣ (faceCol w A P).rootMultiplicity z := by
  obtain ⟨hg,ht⟩ := h.tall.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 15)
    h.jn (by decide : (↑(22:ℕ):ℤ) = 9+15-2) h.equation
  refine ⟨hg,?_⟩
  intro w A hw hx ha hp z
  obtain ⟨h₁,h₂⟩ := ht hw hx ha hp z
  omega

theorem diagonal : Poles.Diagonal P 27 9 4 := by
  have hs : Poles.Sector P 27 9 := ⟨by decide,rfl,h.vertex,h.outer.2⟩
  exact hs.diagonal h.table (by decide) h.reverse.single (by decide) h.pole
    (d := 70) (by decide) rfl rfl

end Ready
end J2.OneSixtyFive.Seven
