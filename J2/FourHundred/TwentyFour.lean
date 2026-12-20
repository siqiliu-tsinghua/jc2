module

public import J2.FourHundred.QuarticOrbitClose

/-! # The third-order cover on track 24 -/

public section
namespace J2.FourHundred

theorem track24 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} (g : Routed P Q H z 2 5 60 20 60 20 10 3 20 7 4 ⟨60,20,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := QuarticOrbit.input g
  obtain ⟨_,u⟩ := QuarticOrbit.start h
  exact u.impossible

end J2.FourHundred
