module

public import J2.Cover.Orbit
public import J2.Path.Apply

/-! # The two marked centers on the double cover -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {z : K} {k : ℕ}

/-- The fixed point has order three. The remaining nine pairs include
a distinguished pair of order at least six. -/
theorem orbit (g : Branch P Q H z 84 2 3 63 21 7 2 21 5 k) (hk : 6 ≤ k) :
    let f := GD.unitLeading (col H)
    f.rootMultiplicity 0 = 3 ∧ ∃ w : K, w ≠ 0 ∧ f.rootMultiplicity w = k ∧
      f.rootMultiplicity (-w) = k ∧
      ∀ t, t ≠ w → t ≠ -w → f.rootMultiplicity t ≤ 3 := by
  obtain ⟨L,_,ho,hz⟩ := g.positions
  have ht := g.column_positions ho
  have hd := ht.total
  rw [GD.unit_degree g.col_ne,g.col_degree] at hd
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 3 := by
    have hf := g.col_zero
    have := ht.order_zero
    rw [GD.unit_order g.col_ne] at this ⊢
    omega
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (z^7) (by decide : 0 < 2)
  have hn : w ≠ 0 := fun he => pow_ne_zero 7 g.root_ne (by rw [← hw,he]; simp)
  refine ⟨h₀,w,hn,?_,?_,?_⟩
  · rw [ht.order hn,hw,hz]
  · rw [ht.order (neg_ne_zero.mpr hn),neg_sq,hw,hz]
  intro t h₁ h₂
  by_cases h : t = 0
  · rw [h,h₀]
  have hh : t^2 ≠ w^2 := mt sq_eq_sq_iff_eq_or_eq_neg.mp (not_or.mpr ⟨h₁,h₂⟩)
  have hs := Cover.two_orders ht.ne hh
  rw [hw,hz] at hs
  rw [ht.order h]
  have := ht.order_zero
  omega

end J2.TwoFiftyTwo.DoubleCover
