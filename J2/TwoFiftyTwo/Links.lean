module

public import J2.Eightfold.Link
public import J2.Eightfold.Sharp
public import J2.Path.Apply
public import J2.TwoFiftyTwo.Side

/-! # Eightfold crossings at the equality of the pole bounds -/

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
    (hc : SideVanish K 2 3 D c l (D+d)) (hl : d*l < D) (hB : 0 < B) (hb : B < b)
    (hq : m ≤ q+b) (hw : 3*b = m)
    (hm : Mark B (GD.unitLeading (col H)) (z^3)) : False := by
  apply sharp h t hq hw hm
  exact link h s hd hu he hc hl hB hb hm

theorem seventh (g : Routed P Q H z 2 3 63 21 24 9 3 1 3 2 8
    ⟨63,21,[(⟨63,21,13,4,21⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 21 = 9+4*l := s.rise
  have hl : l = 3 := by omega
  subst l
  exact exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl vanishing (by decide) (by decide) (by decide) (by decide)
    rfl (mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem eleventh (g : Routed P Q H z 2 3 63 21 42 15 3 1 3 2 8
    ⟨63,21,[(⟨63,21,7,2,21⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 21 = 15+2*l := s.rise
  have hl : l = 3 := by omega
  subst l
  exact exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (SideVanish.light (by decide)) (by decide) (by decide) (by decide) (by decide)
    rfl (mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem twelfth (g : Routed P Q H z 2 3 63 21 51 18 3 1 3 2 8
    ⟨63,21,[(⟨63,21,4,1,21⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 21 = 18+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  exact exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (SideVanish.light (by decide)) (by decide) (by decide) (by decide) (by decide)
    rfl (mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem fifteenth (g : Routed P Q H z 2 3 63 21 60 21 3 1 3 2 8 ⟨60,3,[]⟩) : False := by
  have hm := mark g.toBranch (by decide) (by decide) (by decide +kernel)
  apply sharp g.toBranch g.centered (by decide) rfl hm
  exact direct g.toBranch hm

end J2.TwoFiftyTwo
