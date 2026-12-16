module

public import J2.SeventeenLink.Read

/-! # The exterior weight required by the third moment -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W : Plane K} {z a e w J : K} {A B f p : K[X]}
    {n m i j l k b D d u c M g : ℕ}

/-- The nonzero third moment of the marked root requires an exterior
multiplicity of at least eleven on the side of slope four. -/
theorem Gap.large (h : Gap 27 1 21 27 3 U V P Q)
    (g : Seventeen.Marked 21 P Q f J) :
    ∃ w : K, w ≠ 0 ∧ 10 < (border U).rootMultiplicity w := by
  by_contra! hw
  obtain ⟨M,ht⟩ := Marked.table g
  obtain ⟨_,_,_,a⟩ := g.site
  exact (ht.nonzero a).2 (Marked.zero g ht (by decide)
    (h.read_bounded (k := 32) hw (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl (by decide)))

end J2.SeventeenLink
