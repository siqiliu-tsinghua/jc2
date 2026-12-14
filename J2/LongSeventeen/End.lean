module

public import J2.LongSeventeen.Cubic
public import J2.Path.Apply

/-! # Obstruction at the seventeenfold point of the twenty-four degree column -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial Seventeen Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem eighth (g : Routed P Q H z 2 3 66 24 66 24 3 1 6 2 17 ⟨66,3,[]⟩) : False := by
  obtain ⟨U,V,W,F,J,h⟩ := diagonal g.toBranch
  obtain ⟨hc,T,t,ht⟩ := h.constraint
  obtain ⟨D,B,G,hd⟩ := decompose h.marked t hc ht
  obtain ⟨D',B',G',hv⟩ := hd.cubic
  exact hv.impossible

end J2.LongSeventeen
