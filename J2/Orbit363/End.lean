module

public import J2.Orbit363.Alone
public import J2.Orbit363.Compare

/-! # Exclusion of both fourfold routes of degree 363 -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} {k : ℕ}

theorem exclude (h : Branch P Q H z 121 2 3 88 33 11 4 11 7 k) (hk : k = 2 ∨ k = 5) :
    False := by
  obtain ⟨_,_,_,_,s⟩ := lower h
  obtain ⟨_,_,_,g,_,_,_,hs⟩ := s.tests
  obtain ⟨A,x,e⟩ := quint h hk g hs
  by_cases hp : ∃ t, (GD.unitLeading (col H)).rootMultiplicity t = 2
  · obtain ⟨t,ht⟩ := hp
    obtain ⟨u,m⟩ := e.mixed ht
    obtain ⟨Z,Y,θ,Λ,μ,ν,w,p,h₂,hΛ,hμ,hv,hw⟩ := g.paired m hs
    obtain ⟨S,hS⟩ := Cover.clock h
    exact m.incompatible (GD.unit_clock hS) p h₂ hΛ hμ hv hw
  obtain ⟨Z,Y,θ,Λ,p,h₂,h₃⟩ := g.alone e hs (not_exists.mp hp)
  exact p.impossible h₂ h₃

theorem track7 (g : Routed P Q H z 2 3 88 33 88 33 11 4 11 7 2 ⟨88,11,[]⟩) : False :=
  exclude g.toBranch (.inl rfl)

theorem track8 (g : Routed P Q H z 2 3 88 33 88 33 11 4 11 7 5 ⟨88,11,[]⟩) : False :=
  exclude g.toBranch (.inr rfl)

end J2.Orbit363
