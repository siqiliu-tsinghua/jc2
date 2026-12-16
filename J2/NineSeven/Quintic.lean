module

public import J2.NineSeven.Input
public import J2.NineSeven.Integral
public import J2.Path.Apply

/-! # The two quintic paths through the ninefold root -/

@[expose] public section
noncomputable section
namespace J2.NineSeven
open Polynomial Residue Poles MomentOrder Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V R H : Plane K} {z J : K} {f : K[X]} {b i j w L : ℕ}

open scoped Classical


theorem five (h : Data 3 7 12 3 12 5 P Q R f J) (hr : f.rootMultiplicity 0 = 9) : False := by
  obtain ⟨U,V,g,j,b,d,e,hh,hp,ht⟩ := extract (p := 2) (k := 5) h hr rfl (by decide)
    (by decide +kernel) (by decide +kernel)
  rcases ht with ⟨rfl,rfl,rfl⟩|⟨_,_,_,he⟩
  · exact hh.quintic hp
  · contradiction

theorem five_side (g : Routed P Q H z 3 7 36 12 24 9 3 1 3 2 5
    ⟨36,12,[(⟨36,12,4,1,12⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 12 = 9+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 7 48 36 12 24 9 4 1 3 12 3 at s
  obtain ⟨α,β,R,J,_,_,h⟩ := s.full_coordinates (γ := 5) rfl rfl (by decide)
  exact five h ((GD.unit_order s.col_ne 0).trans s.col_zero)

theorem five_root (g : Routed P Q H z 3 7 36 12 36 12 4 1 12 3 9 ⟨36,4,[]⟩) : False := by
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 5) rfl rfl
  apply five (h.translate (z^4))
  rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C,derivative_X]; simp),eval_add,eval_X,eval_C,zero_add,
    GD.unit_order g.col_ne,g.col_order]

end J2.NineSeven
