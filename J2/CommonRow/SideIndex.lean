module

public import J2.CommonRow.Descendants
import J2.OneFortyFour.Column

/-! # Testing the other centres of a side from its crossing index -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H : Plane K} {f : K[X]} {z α β J : K}
    {r s D n i k c u v a g M B w d e : ℕ}

variable [CharZero K] [IsAlgClosed K] {Z : Plane K} {A b l C k' depth : ℕ} {x : K}

/-- The same index that descends to the crossing must be admissible at
every heavy centre of the outer side. -/
theorem side_index (h : Branch P Q H z g r s M B w 1 d e k)
    (t : PositiveSide P Q Z r s g A b M B u v l D C)
    (hx : (col Z).rootMultiplicity x = k') (hd : D < C*k')
    (h₀ : (col H).rootMultiplicity 0 = 1)
    (hv : u = v*w+a) (hd' : D = v*d+a*B)
    (hn : (r+s)*D-C+a = (r+s)*(a*B)+((r+s)*d-e)*v)
    (hr : D*(((r+s)*d-e)*v) < ((r+s)*D-C)*(v*d)) (depth : ℕ) :
    ∃ i, i*(v*d) = D*(((r+s)*d-e)*v) ∧ admissible r s depth D C k' i k' = true := by
  obtain ⟨α,β,J,ha,hb,hg⟩ := t.coordinates
  have hz := (GD.unit_order t.col_ne 0).trans t.col_zero
  have hB : 0 < B := by
    have := (order_le_degree (col H) (0:K))
    rw [h₀,h.col_degree] at this
    omega
  have hl : B < b := by rw [t.rise]; exact Nat.lt_add_of_pos_right (Nat.mul_pos t.vp' t.pos)
  obtain ⟨i,hi⟩ := CommonRow.index hg (z := 0) (by rwa [hz]) (by rwa [hz])
  have hi' := hi.crossing_covered h t.first.bound t.second.bound ha hb hz hv hd' t.vp'
    rfl hn hr ⟨0,by rw [h₀]; simp⟩ hg.equation hg.jn
  have hw := (GD.unit_order t.col_ne x).trans hx
  refine ⟨i,hi',hi.admissible hw (hg.chart hw hd) ?_ depth⟩
  exact parent_of_order (Nat.zero_lt_of_lt hg.left) hg.monic.ne_zero hg.first (dvd_of_eq hw) x

end J2.CommonRow
