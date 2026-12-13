module

public import J2.Parabolic.Pole

/-! # Exclusion of the (36,9) crossing with a quadruple root -/

@[expose] public section
namespace J2.OneThirtyFive

theorem exclude36 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} (h : Branch P Q H z 45 2 3 36 9 9 2 9 7 4) : False := by
  obtain ⟨U,V,a,t,J,ha,hj,hp,hq,he⟩ := Parabolic.input h
  obtain ⟨j,L,hj',hl,hh⟩ := Parabolic.source hp hq ha hj he
  obtain ⟨ht,hd⟩ := hp.edge ha
  obtain ⟨hu,hf⟩ := hq.edge ha
  exact Quartic.impossible ht hu hd hf hp.next hl hj' hh

end J2.OneThirtyFive
