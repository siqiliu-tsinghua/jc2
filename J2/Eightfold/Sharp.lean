module

public import J2.Eightfold.Direct
public import J2.Residue.CrossingShift

/-! # The sharp aspect ratio at a marked eightfold crossing -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} {M B g b m q : ℕ}

theorem sharp (h : Branch P Q H z g 2 3 M B 3 1 3 2 8)
    (t : Centered P Q 2 3 m b q) (hq : m ≤ q+b) (hw : 3*b = m)
    (hm : Mark B (GD.unitLeading (col H)) (z^3))
    (pole : ∀ {R : Plane K} {A : Polynomial K}, Top (axis 1) P (↑(2*b:ℕ)) →
      Fraction P Q (2*b) A R → A*slice P (2*b) ≠ 0 →
      slice R (2*b-1) ≠ 0 ∧ (A*slice P (2*b)).rootMultiplicity 0 ≤
        (slice R (2*b-1)).rootMultiplicity 0 + 3) : False := by
  obtain ⟨T,hT⟩ := t.toNormal.horizontal_data
  have hp : Top (axis 1) P (↑(2*b:ℕ)) := hT.minimal.horizontal hT.left
  have hs : Top (axis 1) Q (↑(3*b:ℕ)) := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by have := hT.pos; omega) hs.bound
  have hne := hT.top_orders.1
  have ha := pow_ne_zero n hne
  obtain ⟨hn,hord⟩ := pole hp hr (mul_ne_zero ha hne)
  obtain ⟨p,ht,h₁,h₂⟩ := hT.crossing_shift (hT.only_center t hq) (by decide : 0 < 3)
    hw hr ha hn hord h.leading_left.bound h.leading_right.bound
  obtain ⟨a,e,J,_,_,hf⟩ := Cover.face_coordinates h
  apply hm.impossible (hf.move ht)
  · rw [translateY,map_mul,subst_C]
    exact h₁.C_mul a
  · rw [translateY,map_mul,subst_C]
    exact h₂.C_mul e

end J2.Eightfold
