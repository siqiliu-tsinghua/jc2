module

public import J2.Path.SideSeries
public import J2.Path.Apply
public import J2.OneFortyFour.Triple
public import J2.Residue.Unpad

/-! # The fifth residue below the intermediate side of slope eleven -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T : Plane K} {z : K}

theorem eleven_side (g : Routed P Q H z 3 4 72 12 28 8 4 1 4 3 3
    ⟨72,12,[(⟨72,12,11,1,12⟩,[4])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 12 = 8+1*l := s.rise
  have hl : l = 4 := by omega
  subst l
  obtain ⟨U,V,J,h,B,R,hr,hv⟩ := s.next_zero g.toBranch g.centered (d := 7) (t := 6)
    (i := 68) (e := 71) (j := 5) (N := 40) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inl (by decide)) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  obtain ⟨hz,hs⟩ := g.toBranch.orbit_range (l := 1) (by decide) (by decide +kernel)
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero g.toBranch
  exact OneFortyFour.fifth h hz (by omega) hs hr
    (hr.border_of_degree (by decide) (by rw [h.first]; exact h.monic.pow _)
      (by rw [h.first,natDegree_pow,h.degree]) (one_ne_zero (α := K)) (by simp)) hv

end J2.ThreeThirtyNine
