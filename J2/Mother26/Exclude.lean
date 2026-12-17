module

public import J2.Mother26.Equations
public import J2.Mother26.Angle.Lift

/-! # The 26-fold center with an elevenfold pair at degree 336 -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f : K[X]} {a J z : K}

theorem Frame.exclude (h : Frame P Q f a J) : False := by
  obtain ⟨U,V,p,j,g,α,β,L,h₁,s⟩ := h.align
  obtain ⟨m,t,w,hm⟩ := s.mother
  obtain ⟨A,B,u,v,r,c,ha,hv⟩ := s.pair.variation hm
  obtain ⟨k,hk,dk⟩ := jet_truncate 1 (by decide : 0 < 2) (by decide : 0 < 12) ha.jet.base
  obtain ⟨b,e,T,hp⟩ := Test.probes h₁ s
  exact Angle.exclude ha hk (by omega) hm.clock (hp.obstruction ha hk hv)

theorem exclude (h : Routed P Q H z 2 3 80 32 80 32 3 1 16 2 26 ⟨80,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,g⟩ := input h
  exact g.exclude

end J2.Mother26
