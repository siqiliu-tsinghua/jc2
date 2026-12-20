module

public import J2.ThreeNinetyEight.Table
public import J2.CommonRow.Lower
public import J2.CommonRow.Descendants
import J2.UnitGap.Input
import J2.CommonRow.InnerBox

/-! # Two elevenfold centres on the 110 by 22 side -/

@[expose] public section
noncomputable section
namespace J2.DoubleOctuple
open Polynomial Residue Poles CommonRow Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

structure Scene (P Q : Plane K) (f : K[X]) (J z : K) : Prop extends
    Exterior 2 3 44 6 22 208 2 P Q f J where
  low : Level (dir 1 2) P 44
  high : Level (dir 1 2) Q 66
  apart : z ≠ 0
  inner : f.rootMultiplicity 0 = 11
  outer : f.rootMultiplicity z = 11

theorem scene (g : Routed P Q H z 2 3 110 22 33 11 4 1 11 3 8 ⟨110,22,[(⟨110,22,7,1,22⟩,[11])]⟩) :
    ∃ (U V : Plane K), ∃ f J w, Scene U V f J w := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,w,t,hw,hw'⟩ := UnitGap.point legs.head (i := 11) (by decide)
  have hr : 22 = 11+1*l := t.rise
  obtain rfl : l = 11 := by omega
  change PositiveSide P Q T 2 3 132 110 22 33 11 7 1 11 44 6 at t
  obtain ⟨α,β,J,ha,hb,h⟩ := t.coordinates
  have hz := (GD.unit_order t.col_ne 0).trans t.col_zero
  have hm := (GD.unit_order t.col_ne w).trans hw'
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [hz]; decide) (by rw [hz]; decide)
  have he := hi.crossing_covered g.toBranch t.first.bound t.second.bound ha hb hz
    (a := 3) rfl rfl t.vp' rfl rfl (by decide)
    ⟨z^4,by rw [g.toBranch.col_order]; decide⟩ h.equation h.jn
  obtain rfl : i = 208 := by omega
  have ht : Exterior 2 3 44 6 22 208 2 _ _ _ _ :=
    ⟨h,hi,rfl,by decide,⟨0,by rw [hz]; decide,by rw [hz]; decide⟩,by intros; omega⟩
  have hp := (Cover.level (γ := 8) rfl (by decide : 44+1*132 = 22*(7+1))
    g.degrees.left t.first.bound).C_mul α
  obtain ⟨U,V,hu,_,h₁,h₂⟩ := ht.lower (fun _ _ => True) (by intros; trivial)
    trivial (by decide) hp
  exact ⟨U,V,_,J,w,hu,h₁,h₂,hw,hz,hm⟩

end J2.DoubleOctuple
