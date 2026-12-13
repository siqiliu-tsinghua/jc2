module

public import J2.Residue.Single
public import J2.Transfer.Return

/-! # The sharp single-pole case for integral crossings -/

@[expose] public section
noncomputable section
namespace J2.Horizontal
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q T R : Plane K}
    {B : Polynomial K} {r s A b l : ℕ} {e f : ℤ}

/-- When the only finite pole is bounded by the integral aspect ratio, the
estimate at infinity must be sharp. The two mixed charts then admit a
common shift fixing their borders and cutting down both X degrees. -/
theorem crossing_shift (h : Horizontal P Q T r s A b)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ b)
    (hl : 0 < l) (he : l*b = A)
    (hr : Fraction P Q (r*b) B R) (ha : B ≠ 0) (hn : slice R (r*b-1) ≠ 0)
    (hk : (B*slice P (r*b)).rootMultiplicity 0 ≤ (slice R (r*b-1)).rootMultiplicity 0+l)
    (hu : Bound (mixed l 1) P e) (hv : Bound (mixed l 1) Q f) :
    ∃ u : Polynomial K, u.eval 0 = 0 ∧
      Bound (axis 0) (translateY u (reindex (mixed l 1) e 1 P)) e ∧
      Bound (axis 0) (translateY u (reindex (mixed l 1) f 1 Q)) f := by
  have hh := (h.infinity hr ha hn hl he.le).antisymm (h.single_pole hs hr ha hn hk)
  have hp := (h.minimal.horizontal h.left).bound
  have hm := Nat.mul_pos h.data.left_pos h.pos
  obtain ⟨ht,hd,_⟩ := h.top_orders
  have hb := total_bound h.data.left
  have hb' := total_bound h.data.right
  have hD : (slice P (r*b)).natDegree+r*b = r*(A+b) := by rw [hd,mul_add]
  have hE : r*(A+b) = (l+1)*(r*b) := by rw [← he]; ring
  have hg := hr.infinity_common hp hm ha ht hn h.minimal.keller hb hD hl hE hh
  exact return_pair h.minimal.keller hb hb' hp ht hD hm hl hE hg hu hv

end J2.Horizontal
