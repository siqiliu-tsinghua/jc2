module

public import J2.ThreeNinetyOne.SevenSide

/-! # The sevenfold root over the side of slope 9/2 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Seven
open Polynomial Poles Residue Seven360.Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L : Plane K} {z : K} {m : ℕ}

open scoped Classical

omit [IsAlgClosed K] [CharZero K] in
theorem gap (hp : Bound (mixed 3 1) P (↑(m*3:ℕ)))
    (hp' : Bound (mixed (9:ℕ) (2:ℕ)) P (↑(m*42:ℕ))) (a : K) :
    let U := MvPolynomial.C a*reindex (mixed (9:ℕ) (2:ℕ)) (↑(m*42:ℕ)) 1 P
    Bound (inward 3 1) U (-((3:ℤ)*↑(m*12:ℕ))) ∧
      Cluster.focus 3 1 (m*12) U =
        ramify 2 (MvPolynomial.C a*reindex (mixed 3 1) (↑(m*3:ℕ)) 1 P) := by
  obtain ⟨h₁,h₂⟩ := hp'.ramified_gap (w := 3) (d := 3) (m := m*12) hp (by ring) rfl
  refine ⟨h₁.C_mul a,?_⟩
  rw [Cluster.focus,reindex_C_mul,map_mul,ramify_C]
  exact congrArg (MvPolynomial.C a * ·) h₂

theorem input (g : Branch P Q H z 78 3 5 33 12 3 1 3 2 7)
    (p : PositiveSide P Q L 3 5 78 60 18 33 12 9 2 3 42 7) :
    ∃ U V J, Face 3 5 3 2 12 U V (GD.unitLeading (col H)) J ∧
      Seven360.Cubic.Low U V 12 2 := by
  obtain ⟨a,t,J,ha,ht,hf⟩ := Cover.face_coordinates g
  let U := MvPolynomial.C a*reindex (mixed (9:ℕ) (2:ℕ)) (↑(3*42:ℕ)) 1 P
  let V := MvPolynomial.C t*reindex (mixed (9:ℕ) (2:ℕ)) (↑(5*42:ℕ)) 1 Q
  obtain ⟨hp,h₁⟩ := gap (m := 3) g.leading_left.bound p.first.bound a
  obtain ⟨hq,h₂⟩ := gap (m := 5) g.leading_right.bound p.second.bound t
  have hJ : Source U V (3*42) (5*42) (7:ℕ) := by
    obtain ⟨j,_,hj⟩ := p.minimal.keller
    refine ⟨a*t*(-((2:ℕ):K)*j),?_⟩
    have he' : ((7:ℕ):ℤ) = (9:ℕ)-(↑(2:ℕ):ℤ) := rfl
    unfold U V
    rw [localJac_scale,column_source p.first.bound p.second.bound hj,he',Int.cast_natCast,
      ← mul_assoc,← map_mul]
  obtain ⟨_,r,_,hr,_,eq⟩ := p.powers
  have hb : border V = C (t*r)*(col L)^5 := by
    unfold V
    rw [map_mul,border_C,p.second.bound.border_reindex,eq]
    change _*col _ = _
    rw [map_mul,col_C,map_pow,← mul_assoc,← map_mul]
  have hn := C_ne_zero.mpr (mul_ne_zero ht hr)
  have hm := pow_ne_zero 5 p.col_ne
  have ho (z : K) : (border V).rootMultiplicity z = 5*(col L).rootMultiplicity z := by
    rw [hb,rootMultiplicity_mul (mul_ne_zero hn hm),rootMultiplicity_C,zero_add,order_pow p.col_ne]
  refine ⟨_,_,_,hf,SideChart.low (P := U) (Q := V)
    ⟨?_,?_,hJ.swap,?_,by rw [ho,p.col_zero],?_,hp,hq,h₁,h₂,hf,simple g (by decide) rfl⟩⟩
  · exact (Cover.level (γ := 11) (B := 18) (by decide) (by decide)
      p.degrees.left p.first.bound).C_mul a
  · exact (Cover.level (γ := 11) (B := 18) (by decide) (by decide)
      p.degrees.right p.second.bound).C_mul t
  · rw [hb,natDegree_mul hn hm,natDegree_C,zero_add,natDegree_pow,p.col_degree]
  intro z hz
  rw [ho]
  exact Nat.mul_le_mul_left 5 (p.col_order_le hz)

theorem _root_.J2.ThreeNinetyOne.track8 (g : Routed P Q H z 3 5 60 18 33 12 3 1 3 2 7 ⟨60,6,[(⟨60,18,9,2,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,p⟩ := hp.head.realize
  have hh : 18 = 12+2*l := p.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q L 3 5 78 60 18 33 12 9 2 3 42 7 at p
  obtain ⟨U,V,J,h,hv⟩ := input g.toBranch p
  obtain ⟨hr,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  exact SevenGap.Isolated.exclude ⟨h,hr,hs⟩ (by decide) hv

end J2.ThreeNinetyOne.Seven
