module

public import J2.Twenty345.Five.Centers

/-! # Factoring the sixteen sites at the two centres -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Five
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {w : ResidueField A} {j : ℕ} {B : Polynomial A}

theorem part_same {k n : ℕ} (h : num (fibre s (red x) z) m k = n)
    (hs : num s m k = n) : part s (red x) m k = (X-C z)^n := by
  have he : fibre (fibre s (red x) z) m k = fibre s m k := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨hi,hm⟩ := mem_fibre.mp hi
      exact mem_fibre.mpr ⟨(mem_fibre.mp hi).1,hm⟩
    exact hs.le.trans h.ge
  unfold num at hs
  rw [part,sites_same _ _ z,hs]
  intro i hi
  rw [← he] at hi
  exact (mem_fibre.mp (mem_fibre.mp hi).1).2

theorem part_nonzero (h : num (fibre s (red x) z) m 0 = 0) :
    (part s (red x) m 0).eval z ≠ 0 := by
  rw [part,sites,eval_prod]
  refine Finset.prod_ne_zero_iff.mpr (fun i hi => ?_)
  rw [eval_sub,eval_X,eval_C,sub_ne_zero]
  intro e
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  have hh : 0 < num (fibre s (red x) z) m 0 :=
    Finset.card_pos.mpr ⟨i,mem_fibre.mpr ⟨mem_fibre.mpr ⟨hi,e.symm⟩,hm⟩⟩
  omega

namespace Centers
variable (p : Centers s x m z w j)
include p

theorem light : num s m 1 = 5-2*j := by
  have := p.total.light p.upper
  rw [p.count] at this
  omega

theorem size : s.card+j = 10+num s m 0 := by
  have hh := (counts p.upper).1
  rw [p.light,p.count,p.total.triples] at hh
  have := p.bound
  omega

theorem small_size : (fibre s (red x) w).card = 5-j := by
  rw [shape_card p.right]
  have := p.bound
  omega

theorem separate :
    sites s (red x) = (X-C z)^5*(X-C w)^(5-j)*part s (red x) m 0 := by
  rw [(factored _ p.upper).1,part_same p.left.triples p.total.triples,
    part_same p.right.doubles p.count,part_same p.right.singles p.light,
    mul_assoc _ ((X-C w)^j),← pow_add]
  have := p.bound
  rw [show j+(5-2*j) = 5-j by omega]

theorem outside :
    sites (s \ fibre s (red x) z) (red x) = (X-C w)^(5-j)*part s (red x) m 0 ∧
    sites (s \ fibre s (red x) w) (red x) = (X-C z)^5*part s (red x) m 0 := by
  have hz := sites_sdiff (red x) (fibre_sub s (red x) z)
  have hw := sites_sdiff (red x) (fibre_sub s (red x) w)
  rw [sites_fibre,shape_card p.left,p.separate] at hz
  rw [sites_fibre,p.small_size,p.separate] at hw
  constructor
  · apply mul_right_cancel₀ ((monic_X_sub_C z).pow 5).ne_zero
    rw [hz];ring
  apply mul_right_cancel₀ ((monic_X_sub_C w).pow (5-j)).ne_zero
  rw [hw];ring

end Centers

end J2.Twenty345.Five
