module

public import J2.ThreeEightyFour.AtlasRemaining
public import J2.ThreeEightyFour.AtlasEightRows
import J2.ThreeEightyFour.AtlasEightScalars
import J2.ThreeEightyFour.AtlasIdentity
import J2.ThreeEightyFour.AtlasBridges

/-! # The ramified diagrams and the last path at degree 384 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z a b J : K} {f : K[X]}

namespace Atlas

omit [IsAlgClosed K] in
theorem Grid.EightRows.impossible {e h l q u v w : K}
    (p : Grid.EightRows e h l q u v w) : False := by
  have h₀ := p.obstruction0
  have h₁ := p.obstruction1
  have h₂ := p.obstruction2
  rw [Grid.Endgame.bridge0] at h₀
  rw [Grid.Endgame.bridge1] at h₁
  rw [Grid.Endgame.bridge2] at h₂
  apply Grid.Endgame.impossible p.not_zero (sub_ne_zero.mpr p.not_one) p.wn p.gap h₀
  · exact (mul_eq_zero.mp h₁).resolve_left (by norm_num)
  · exact (mul_eq_zero.mp h₂).resolve_left (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) p.wn) p.not_zero)
        (sub_ne_zero.mpr p.not_one)) (pow_ne_zero _ p.gap))

theorem Remaining.impossible (h : Remaining P Q f a b J) : False := by
  obtain ⟨p,hp⟩ := h.grid
  exact hp.eight.impossible

end Atlas

theorem track25 (g : Routed P Q H z 2 3 96 32 96 32 4 1 32 3 24 ⟨96,32,[]⟩) : False := by
  obtain ⟨U,V,f,a,b,J,h⟩ := Atlas.remaining g
  exact h.impossible

end J2.ThreeEightyFour
