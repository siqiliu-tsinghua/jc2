module

public import J2.SixPair.Weights
public import J2.GD.WeightedSqrt

/-! # A lone sixfold root cannot satisfy the five diagonal moments -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem Frame.pair (h : Frame 1 P Q R f J) (hs : Data.DoubleSide P 28 14 a) :
    f.rootMultiplicity 1 = 6 := by
  refine h.one.resolve_left (fun hl => ?_)
  obtain ⟨A,B,c,he,hm⟩ := h.moments hs hl
  have hq : GD.QuietAtInfinity A (quad a*B) 5 := by
    intro j hj
    rw [he.da]
    exact hm j (by omega)
  have ht := GD.weighted_sqrt he h.jn (quad_degree a)
    (mul_ne_zero X_ne_zero (X_sub_C_ne_zero a)) hq (by decide) (by decide) (by decide)
  have := ht.2
  omega

end J2.SixPair
