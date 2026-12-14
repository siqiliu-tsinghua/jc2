module

public import J2.Poles.SideCap
public import J2.TwoSeven.Pole
public import J2.Seven.End

/-! # The sevenfold cluster beneath the intermediate side of slope nine halves -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H L : Plane K}
    {z : K} {l : ℕ}

theorem fifth (h : Branch P Q H z 80 2 3 28 8 4 1 4 3 7)
    (s : PositiveSide P Q L 2 3 80 64 16 28 8 9 2 l 16 7) : False := by
  obtain ⟨U,V,J,g,hp,hq⟩ := side_cap h s rfl rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by intro i h₁ h₂; omega)
  have ho := (GD.unit_order h.col_ne _).trans h.col_order
  have f := g.translate (z^4)
  have ht := TwoSeven.column f.monic f.degree (by
    rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,
      ← rootMultiplicity_eq_natTrailingDegree,ho]) f.first f.second f.jn f.equation
  obtain ⟨_,_,_,hh⟩ := Seven.frame_of ht
    (hp.subst (bound_x _ _) (bound_center (by decide) _))
    (hq.subst (bound_x _ _) (bound_center (by decide) _))
  exact hh.impossible

end J2.TwoForty
