module

public import J2.TwoForty.Sevens.Slope
public import J2.TwoTwentyEight.Second

/-! # The seventh-order column with one additional horizontal root at (160,240) -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Moment TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {f : Polynomial K} {J z : K}

theorem Sevens.Capped.regime (h : Sevens.Capped P Q f J) : HasRegime P Q f := by
  intro M D E N Z hm r t hn hd
  have p : Box P 8 32 := ⟨h.leftCap,h.hp⟩
  have q : Box Q 12 48 := ⟨h.rightCap,h.hq⟩
  rcases t.degree h.toSevens p q hn with hl|⟨he,G,hG⟩
  · obtain ⟨G,hG⟩ := h.width
    exact .line hl (h.slope r hm hd) (r.variance hm h.first p (a := 3) hG)
  exact .full he.le (r.variance hm h.first p (a := 4) hG)

theorem fifteenth (h : Branch P Q H z 80 2 3 60 16 4 1 4 3 7) (w : Normal P Q 2 3 64 16) :
    False := by
  obtain ⟨U,V,F,L,g⟩ := Sevens.setup h w
  exact g.toSevens.impossible g.hp g.regime

end J2.TwoForty
