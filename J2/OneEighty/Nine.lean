module

public import J2.OneFortyFour.Five
public import J2.Poles.ResidueDegree
public import J2.Primitive.Horizontal

/-! # The thirteenth coefficient exceeds the residue bound at 36/12 -/

@[expose] public section
namespace J2.OneEighty
open Poles OneFortyFour

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem exclude36 (h : Branch P Q H z 60 2 3 36 12 4 1 12 3 9)
    (w : Normal P Q 2 3 48 12) : False := by
  have hl : ∀ t : K, t ≠ 0 → (slice P 24).rootMultiplicity t < 24 := by
    apply h.light_others w
    intro F G t ht
    have := ht.heavy
    omega
  obtain ⟨U,V,f,W,J,g,hp,_⟩ := principal_of_orders h w rfl (n := 24) rfl (.inr hl)
  have ht := g.chart (by decide) (by decide) (by decide) (by decide) (by decide)
  have hj : Jet U V W J := ⟨by decide,g.poly,ht.first,ht.second,g.jn,g.equation⟩
  have hh := g.poly.outer_bound g.pos g.top g.source (by decide) le_rfl hp (critical_nine hj)
  exact absurd hh.1 (by decide)

end J2.OneEighty
