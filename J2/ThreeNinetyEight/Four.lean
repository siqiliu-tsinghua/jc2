module

public import J2.ThreeNinetyEight.Table
public import J2.Four363.End

/-! # One or two fourfold roots with a second light horizontal centre -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track2 (g : Routed P Q H z 3 11 27 9 24 9 3 1 3 2 4 ⟨24,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,J,t,hs⟩ := RatioMoment.series g.toBranch (h.minimal.horizontal h.left)
    (by decide : 0 < 3*(3*9)) (p := 1) (e := 9) rfl
  apply Four363.exclude_control g.toBranch t
  exact RatioMoment.control h (by decide) (h.only_center g.centered (by decide))
    (h.order_zero g.centered) (by decide) (by decide) (by decide) hs rfl rfl
    (by rw [map_pow,t.first]; exact (t.monic.pow _).pow _)
    (by rw [map_pow,t.first,natDegree_pow,natDegree_pow,t.degree])

end J2.ThreeNinetyEight
