module

public import J2.TwinTriples.Parent
public import J2.PowerTrace.Side
public import J2.Path.SideOrbits
public import J2.Poles.Factors

/-! # Two independent quadruple parents on the seven-to-one side -/

@[expose] public section
noncomputable section
namespace J2.TwinTriples
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K]
    {P Q R B U V H : Plane K} {f g l A Z S T : K[X]} {J z a b x y u v : K}
variable [IsAlgClosed K]

theorem quadruples (h : Data 5 7 16 6 8 8 P Q R f J)
    (h₀ : f.rootMultiplicity 0 = 4) (hz : f.rootMultiplicity z = 4) (hn : z ≠ 0) : False := by
  have hp : border P = C 1*((X-C 0)^20*(X-C z)^20) := by
    rw [h.first,pair_roots h.monic h.degree h₀ hz hn.symm,mul_pow,
      ← pow_mul,← pow_mul,map_one,one_mul]
  have hx : AtIndex P Q 40 500 36 0 := by
    simpa only [pow_one] using h.table.power_vanish (G := 240) (H := 336) (p := 1)
      (i := 36) (j := 100) (by decide) (by decide) h.source (by decide) rfl rfl
      (by decide) rfl (by decide) 500
  have hy := h.table.power_vanish (G := 240) (H := 336) (p := 2)
    (i := 147) (j := 437) (by decide) (by decide) h.source (by decide) rfl rfl
    (by decide) rfl (by decide) 500
  obtain ⟨x,x',hx,hx',hxx⟩ := hx.split (k := 20) (l := 20) (by decide) (by decide)
    (by decide) one_ne_zero hn.symm hp
  obtain ⟨y,y',hy,hy',hyy⟩ := hy.split (k := 20) (l := 20) (by decide) (by decide)
    (by decide) one_ne_zero hn.symm hp
  rw [map_pow] at hy hy'
  rw [show x' = -x by linear_combination -hxx] at hx'
  rw [show y' = -y by linear_combination -hyy] at hy'
  exact (parent h.toFace h₀ hx hy).cancel (parent h.toFace hz hx' hy') h.jn

theorem exclude (g : Routed P Q H z 5 7 40 8 12 4 4 1 4 3 3
    ⟨40,8,[(⟨40,8,7,1,8⟩,[4])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨L,l,T,s,ho,hl⟩ := hh.head.orbits
  change PositiveSide P Q L 5 7 48 40 8 12 4 7 1 l 16 6 at s
  obtain ⟨α,β,R,J,_,_,h⟩ := s.full_coordinates (γ := 8) rfl rfl (by decide)
  obtain ⟨w,hw,ht⟩ := Cluster.realize s.col_ne ho (n := 4) (by simp [hl])
  exact quadruples h ho.order_zero ((GD.unit_order s.col_ne w).trans ht) hw

end J2.TwinTriples
