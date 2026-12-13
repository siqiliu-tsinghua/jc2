module

public import J2.TwoSixteen.Third
public import J2.Residue.CrossingShift
public import J2.Path.Apply

/-! # Eliminating the three eightfold tracks of height eighteen -/

@[expose] public section
noncomputable section
namespace J2.TwoSixteen
open Residue Eightfold

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} {M B m : ℕ}

theorem eighteen (h : Branch P Q H z 72 2 3 M B 3 1 3 2 8)
    (hc : Centered P Q 2 3 54 18 m) (he : 36 ≤ m)
    (hm : Mark B (GD.unitLeading (col H)) (z^3))
    (hpole : ∀ {A : Polynomial K} {R : Plane K}, Top (axis 1) P 36 → Fraction P Q 36 A R →
      A*slice P 36 ≠ 0 → Third (slice R 35) (A*slice P 36)) : False := by
  obtain ⟨T,g⟩ := hc.toNormal.horizontal_data
  have hp : Top (axis 1) P 36 := g.minimal.horizontal g.left
  have hq : Top (axis 1) Q 54 := g.minimal.horizontal_right g.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have hs : slice P 36 ≠ 0 := g.top_orders.1
  have ha := pow_ne_zero n hs
  obtain ⟨hn,hk⟩ := hpole hp hr (mul_ne_zero ha hs)
  obtain ⟨u,hu,h₁,h₂⟩ := g.crossing_shift (g.only_center hc (by omega)) (by decide : 0 < 3)
    rfl hr ha hn hk h.leading_left.bound h.leading_right.bound
  obtain ⟨a,b,J,_,_,hf⟩ := Cover.face_coordinates h
  apply hm.impossible (hf.move hu)
  · rw [translateY,map_mul,subst_C]
    exact h₁.C_mul a
  · rw [translateY,map_mul,subst_C]
    exact h₂.C_mul b

theorem second (g : Routed P Q H z 2 3 54 18 33 12 3 1 3 2 8
    ⟨54,18,[(⟨54,18,7,2,18⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 18 = 12+2*l := s.rise
  have hl : l = 3 := by omega
  subst l
  have hm := mark g.toBranch (by decide) (by decide) (by decide +kernel)
  exact eighteen g.toBranch g.centered (by decide) hm
    (intermediate g.toBranch s (by decide) rfl hm)

theorem third_track (g : Routed P Q H z 2 3 54 18 42 15 3 1 3 2 8
    ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 18 = 15+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  have hm := mark g.toBranch (by decide) (by decide) (by decide +kernel)
  exact eighteen g.toBranch g.centered (by decide) hm
    (intermediate g.toBranch s (by decide) rfl hm)

theorem fifth (g : Routed P Q H z 2 3 54 18 51 18 3 1 3 2 8 ⟨51,3,[]⟩) : False :=
  eighteen g.toBranch g.centered (by decide)
    (mark g.toBranch (by decide) (by decide) (by decide +kernel)) (direct g.toBranch)

end J2.TwoSixteen
