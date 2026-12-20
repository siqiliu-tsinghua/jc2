module

public import J2.ThreeNinetyEight.Table
public import J2.CommonRow.Descendants
import J2.UnitGap.Input
import J2.CommonRow.InnerBox
import J2.Cover.Full

/-! # The two centres of multiplicity fifteen above the degree 396 branch -/

@[expose] public section
noncomputable section
namespace J2.TwinFifteen
open Polynomial Residue Poles CommonRow Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

structure Scene (P Q : Plane K) (f : K[X]) (J z : K) : Prop extends
    Face 2 3 18 3 30 P Q f J where
  index : Index 2 3 18 87 P Q f 78
  terms : ∃ T, Residue.Table P Q T 60 90 5
  apart : z ≠ 0
  inner : f.rootMultiplicity 0 = 15
  outer : f.rootMultiplicity z = 15

theorem scene (g : Routed P Q H z 2 3 102 30 42 15 3 1 3 2 8 ⟨102,6,[(⟨102,30,4,1,6⟩,[15])]⟩) :
    ∃ (U V : Plane K), ∃ f J w, Scene U V f J w := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,w,t,hw,hw'⟩ := UnitGap.point legs.head (i := 15) (by decide)
  have hr : 30 = 15+1*l := t.rise
  obtain rfl : l = 15 := by omega
  change PositiveSide P Q T 2 3 132 102 30 42 15 4 1 15 18 3 at t
  obtain ⟨α,β,J,ha,hb,h⟩ := t.coordinates
  have hz := (GD.unit_order t.col_ne 0).trans t.col_zero
  have hm := (GD.unit_order t.col_ne w).trans hw'
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [hz]; decide) (by rw [hz]; decide)
  have he := hi.crossing_covered g.toBranch t.first.bound t.second.bound ha hb hz
    (a := 1) rfl rfl t.vp' rfl rfl (by decide)
    ⟨z^3,by rw [g.toBranch.col_order]; decide⟩ h.equation h.jn
  obtain rfl : i = 78 := by omega
  have hp := (Cover.level (γ := 5) rfl (by decide : 18+1*132 = 30*(4+1))
    g.degrees.left t.first.bound).C_mul α
  have hq := (Cover.level (γ := 5) rfl (by decide : 18+1*132 = 30*(4+1))
    g.degrees.right t.second.bound).C_mul β
  refine ⟨_,_,_,J,w,h,hi,?_,hw,hz,hm⟩
  refine Residue.table ⟨hp.axis_of_level (by decide),?_⟩ (by decide) (by decide) hp hq
  change Bound (dir 1 5) _ ((↑(2*30:ℕ))*(5:ℤ)) at hp
  have hd : ((GD.unitLeading (col T))^2).natDegree = 2*30 := by rw [natDegree_pow,h.degree]
  change slice _ (2*30) = 1
  rw [hp.slice_corner,h.first,← hd,Polynomial.coeff_natDegree,(h.monic.pow 2).leadingCoeff,map_one]

end J2.TwinFifteen
