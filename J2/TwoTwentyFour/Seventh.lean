module

public import J2.TwoTwentyFour.Seventh.EighthPower

/-! # The 42/14 configuration at (168,224) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem seventh (h : Branch P Q H z 56 3 4 42 14 7 2 14 5 6) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := Seventh.input h
  obtain ⟨_,_,hr⟩ := Seventh.make hh
  obtain ⟨_,_,hp⟩ := Seventh.normalize hr
  obtain ⟨_,_,_,_,_,_,hc⟩ := Seventh.center hp
  obtain ⟨_,_,_,_,J,hn,hd,hf⟩ := Seventh.model hc
  obtain ⟨_,_,_,_,_,_,_,hs⟩ := Seventh.system hd hf hn
  exact hs.impossible

end J2.TwoTwentyFour
