module

public import J2.FourHundred.Table
public import J2.FourHundred.SixteenMoments
public import J2.TripleSixteen.End

/-! # The sixteenfold centre on the side of slope five -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles Cluster TripleSixteen

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

open scoped Classical

theorem track19 (g : Routed P Q H z 3 4 80 20 60 16 4 1 4 3 3 ⟨80,20,[(⟨80,20,5,1,20⟩,[4])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨M,l,s⟩ := legs.head.realize
  have he : 20 = 16+1*l := s.rise
  obtain rfl : l = 4 := by omega
  change PositiveSide P Q M 3 4 100 80 20 60 16 5 1 4 20 4 at s
  obtain ⟨a,b,R,J,ha,hb,h⟩ := s.full_coordinates (γ := 6) rfl rfl (by decide)
  obtain ⟨α,β,L,hα,hβ,hf⟩ := Cover.face_coordinates g.toBranch
  have hp := s.first.bound
  have hq := s.second.bound
  rw [Nat.cast_one] at hp hq
  obtain ⟨h₁,h₂⟩ := hp.parent_gap a (m := 48) g.leading_left.bound (d := 1) rfl rfl
  obtain ⟨h₃,h₄⟩ := hq.parent_gap b (m := 64) g.leading_right.bound (d := 1) rfl rfl
  have t : Sixteen.Step (MvPolynomial.C a*reindex (mixed 5 1) 60 1 P)
      (MvPolynomial.C b*reindex (mixed 5 1) 80 1 Q) R (GD.unitLeading (col M))
      (GD.unitLeading (col H)) J L (α/a) (β/b) := by
    refine ⟨h,?_,?_,h₁,h₃,div_ne_zero hα ha,div_ne_zero hβ hb,?_,multiplicities g.toBranch⟩
    · rw [GD.unit_order s.col_ne,s.col_zero]
    · intro z hz
      rw [GD.unit_order s.col_ne]
      exact s.col_order_le hz
    · erw [focus,focus,h₂,h₄,← mul_assoc,← mul_assoc,← map_mul,← map_mul,
        div_mul_cancel₀ _ ha,div_mul_cancel₀ _ hb]
      exact hf
  obtain ⟨w,hm,hv⟩ := zero_moments t.child t.orders (fun _ => t.test)
  obtain ⟨x,_,hx,_⟩ := Cover.orbit g.toBranch
  obtain ⟨ha,hb⟩ := Cover.positive_zero g.toBranch
  obtain ⟨n,A,B,L,T,c,hn,hs⟩ := collect t.child t.orders hm hv
    ⟨x,(mem_group (by decide)).mpr (hx x rfl)⟩ (by omega)
  obtain ⟨R,hR,A,H,L,D,T,J,s,hv,hm,hd,he⟩ := hs.reduce
  rcases hn with rfl|rfl
  · exact Four.impossible s hv hm (by omega) he
  rcases (by omega : T.natDegree = 0 ∨ T.natDegree = 1) with ht|ht
  · exact Five.impossible s hv hm ht he
  exact Linear.impossible s hv hm ht he

end J2.FourHundred
