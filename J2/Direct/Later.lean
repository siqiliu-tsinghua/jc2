module

public import J2.Direct.Slots
public import J2.Direct.Four.End
public import J2.Direct.Five.End

/-! # Two direct triple exclusions above degree 200 -/

@[expose] public section
namespace J2.Direct

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem Four.exclude (h : Branch P Q H z 16 9 13 12 4 4 1 4 3 3) : False :=
  Direct.exclude four (by decide) Four.impossible h

theorem Five.exclude (h : Branch P Q H z 16 11 16 12 4 4 1 4 3 3) : False :=
  Direct.exclude five (by decide) Five.impossible h

end J2.Direct
