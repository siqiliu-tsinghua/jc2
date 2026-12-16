module

public import J2.TripleSixteen.Input
public import J2.TripleSixteen.Normalize
public import J2.TripleSixteen.FourEnd
public import J2.TripleSixteen.FiveEnd
public import J2.TripleSixteen.LinearEnd

/-! # Exclusion of the sixteenfold column at degree 304 -/

@[expose] public section
noncomputable section
namespace J2.TripleSixteen
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K}

theorem exclude (h : Branch P Q H z 76 3 4 60 16 4 1 4 3 3) : False := by
  obtain ⟨n,A,H,L,T,c,J,hn,hs⟩ := input h
  obtain ⟨R,hR,A,H,L,D,T,J,s,hv,hm,hd,he⟩ := hs.reduce
  rcases hn with rfl|rfl
  · exact Four.impossible s hv hm (by omega) he
  rcases (by omega : T.natDegree = 0 ∨ T.natDegree = 1) with ht|ht
  · exact Five.impossible s hv hm ht he
  exact Linear.impossible s hv hm ht he

end J2.TripleSixteen
