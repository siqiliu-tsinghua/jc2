module

public import J2.ThreeNinetyEight.Table
import J2.ThreeNinetyEight.FiveEnds

/-! # The two routes at slope eleven over two with ratio five to six -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track23 (g : Routed P Q H z 5 6 55 11 55 11 11 2 11 9 2 ⟨55,11,[]⟩) : False := by
  obtain ⟨U,V,J,h⟩ := IntegralAxis.unit g.toBranch (γ := 13) rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨w,hw,s⟩ := Fives.sizes g.toBranch (by decide) (by decide)
  exact Fives.double h s hw

theorem track24 (g : Routed P Q H z 5 6 55 11 55 11 11 2 11 9 3 ⟨55,11,[]⟩) : False := by
  obtain ⟨U,V,J,h⟩ := IntegralAxis.unit g.toBranch (γ := 13) rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨w,hw,s⟩ := Fives.sizes g.toBranch (by decide) (by decide)
  exact Fives.triple h s hw

end J2.ThreeNinetyEight
