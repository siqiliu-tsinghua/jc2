module

public import J2.TwoTwentyEight.Twin
public import J2.TwoTwentyEight.PairFactor

/-! # The quadratic factor and degree-eight clock for two sevens -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K}

abbrev Mother (f M : Polynomial K) := PairFactor f M 7 2

/-- Local data shared by the full and nonconstant leading columns. -/
structure Sevens (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Poles.Face 2 3 4 3 16 P Q f J where
  leftRoot : f.rootMultiplicity 0 = 7
  rightRoot : f.rootMultiplicity 1 = 7
  simple : ∀ t : K, t ≠ 0 → t ≠ 1 → f.rootMultiplicity t ≤ 1
  hp : Bound (axis 1) P 32
  hq : Bound (axis 1) Q 48

theorem Twin.core (h : Twin P Q R f J) : Sevens P Q f J :=
  ⟨h.toFace,h.leftRoot,h.rightRoot,h.simple,h.table.monic.bound,
   h.table.second.axis_of_level (by decide)⟩

theorem Sevens.top (h : Sevens P Q f J) : (slice P 32).eval 0 = 1 := by
  rw [slice_border,h.first,← show (f^2).natDegree = 32 by rw [natDegree_pow,h.degree]]
  exact (h.monic.pow 2).coeff_natDegree

theorem Sevens.factor (h : Sevens P Q f J) : ∃ M, Mother f M :=
  pair_factor h.toFace h.leftRoot h.rightRoot rfl

theorem Mother.clock [CharZero K] [IsAlgClosed K] (hm : Mother f M) (h : Sevens P Q f J) :
    ∃ T : Polynomial K, T.natDegree = 8 ∧
      17*derivative (span K)*M*T-span K*derivative M*T-4*span K*M*derivative T = 1 := by
  obtain ⟨T,ht,he⟩ := hm.reduce h.toFace (by decide) h.simple
  refine ⟨T,by omega,?_⟩
  norm_num at he
  linear_combination he

end J2.TwoTwentyEight
