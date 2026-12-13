module

public import J2.Approx.DoubleTest

/-! # Both families of double roots at degree 192 -/

@[expose] public section
namespace J2.OneNinetyTwo

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem five_pairs (h : Branch P Q H z 64 2 3 48 16 16 5 16 11 2) : False :=
  h.no_doubles (a := 23) (by decide +kernel)

theorem pairs (h : Branch P Q H z 64 2 3 56 8 8 1 8 7 2) : False :=
  h.no_doubles (a := 11) (by decide +kernel)

end J2.OneNinetyTwo
