module

public import J2.Eightfold.Link
public import J2.Residue.CrossingShift
public import J2.Path.Apply

/-! # Two eightfold crossings at the equality of the pole bounds -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Residue Eightfold

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L : Plane K} {z : K} {M B u v g b l m q D c d : ℕ}

theorem exclude_at_equality (h : Branch P Q H z g 2 3 M B 3 1 3 2 8)
    (s : PositiveSide P Q L 2 3 g m b M B u v l D c)
    (t : Centered P Q 2 3 m b q)
    (hd : 0 < d) (hu : u = v*3+d) (he : D = v*3+d*B)
    (hc : c*l ≤ D) (hl : d*l < D) (hB : 0 < B) (hb : B < b)
    (hq : m ≤ q+b) (hw : 3*b = m)
    (hm : Mark B (GD.unitLeading (col H)) (z^3)) : False := by
  obtain ⟨T,hT⟩ := t.toNormal.horizontal_data
  have hp : Top (axis 1) P (↑(2*b:ℕ)) := hT.minimal.horizontal hT.left
  have hs : Top (axis 1) Q (↑(3*b:ℕ)) := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by omega) hs.bound
  have hne := hT.top_orders.1
  have ha := pow_ne_zero n hne
  obtain ⟨hn,hord⟩ := link h s hd hu he hc hl hB hb hm hp hr (mul_ne_zero ha hne)
  obtain ⟨p,ht,h₁,h₂⟩ := hT.crossing_shift (hT.only_center t hq) (by decide : 0 < 3)
    hw hr ha hn hord h.leading_left.bound h.leading_right.bound
  obtain ⟨a,e,J,_,_,hf⟩ := Cover.face_coordinates h
  apply hm.impossible (hf.move ht)
  · rw [translateY,map_mul,subst_C]
    exact h₁.C_mul a
  · rw [translateY,map_mul,subst_C]
    exact h₂.C_mul e

theorem eleventh (g : Routed P Q H z 2 3 63 21 42 15 3 1 3 2 8
    ⟨63,21,[(⟨63,21,7,2,21⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 21 = 15+2*l := s.rise
  have hl : l = 3 := by omega
  subst l
  exact exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem twelfth (g : Routed P Q H z 2 3 63 21 51 18 3 1 3 2 8
    ⟨63,21,[(⟨63,21,4,1,21⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 21 = 18+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  exact exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (mark g.toBranch (by decide) (by decide) (by decide +kernel))

end J2.TwoFiftyTwo
