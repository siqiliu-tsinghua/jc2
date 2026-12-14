module

public import J2.TwoForty.Fifteen.Integer
public import J2.TwoForty.Fifteen.Eleven.End
public import J2.TwoForty.Fifteen.Tenfold.End

/-! # The last track at degree 240 -/

@[expose] public section
noncomputable section
namespace J2.TwoForty

theorem sixteenth {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} (h : Branch P Q H z 80 2 3 60 20 4 1 20 3 15) : False := by
  obtain ⟨r,U,V,J,u,L,a,c,g⟩ := Fifteen.rows h
  have hr := g.cases
  obtain ⟨A,D,R,B,E,T,F,G,J',u',L',a',c',hn⟩ := g.normal hr
  obtain ⟨σ,hs⟩ := hn.data (by omega)
  rcases hr with rfl|rfl
  · exact Fifteen.Eleven.exclude hs
  exact Fifteen.Tenfold.exclude hs

end J2.TwoForty
