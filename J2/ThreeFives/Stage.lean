module

public import J2.ThreeFives.Quadratic

/-! # Both outputs at a nonzero reverse centre -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Poles Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {r s E : ℕ} {z J L d : K} {f : Polynomial K}

def move (a : K) (P : Plane K) := subst (x K) (shiftY 2 a) P

theorem back (a : K) (P : Plane K) : move (-a) (move a P) = P := by
  simp [move,shiftY,subst_subst]

structure Side (P : Plane K) (E : ℕ) (L d : K) : Prop where
  grid : Grid P 1 3 E
  high : Level (dir 1 2) P (2*E)
  low : Bound (inward 8 1) (move (-L) P) (-(E:ℤ))
  first : Bound (dir 1 (-1)) P E
  other : d = 0 ∧ Bound (dir 2 1) P (2*E) ∨ d ≠ 0 ∧ Bound (dir 1 (-1)) (move d P) E

structure Stage (r s : ℕ) (P Q R : Plane K) (f : Polynomial K) (z J : K) : Prop extends
    Poles.Data r s 8 5 16 11 P Q R f J where
  order : f.rootMultiplicity z = 5
  level : Level (dir 1 2) P (2*(r*8))
  gp : Grid P 1 3 (↑(r*8:ℕ))
  gq : Grid Q 1 3 (↑(s*8:ℕ))

def mass (P : Plane K) (E : ℕ) (a : K) :=
  (faceCol (dir 1 2) (↑(2*E:ℕ)*2) P).rootMultiplicity a

theorem mass_move (P : Plane K) (a : K) (hb : Level (dir 1 2) P (2*E))
    (ha : mass P E a ≠ 0) : mass (move a P) E 0 = mass P E a := by
  unfold mass at *
  simpa [move] using quadratic_shift (z := 0) hb a (by simpa using ha)

theorem weaken (h : Bound (dir 2 1) P (2*E)) : Bound (dir 1 (-1)) P E := by
  intro m hm
  have hh := h _ hm
  rw [wt_dir] at hh ⊢
  omega

variable [CharZero K] [IsAlgClosed K]

namespace Stage
variable (g : Stage r s P Q R f z J)
include g

theorem orders : Outward P (↑(r*8:ℕ)) Q (↑(s*8:ℕ)) (↑(s*8:ℕ)) ∧
    RightOrders P (2*(r*8)) (r*8) := by
  rw [show 2*(r*8) = r*16 by omega]
  exact g.toFace.outward (by decide) (by decide) (by decide)
    (z := z) (by rw [g.order]; decide) (by rw [g.order]; decide)

omit [CharZero K] [IsAlgClosed K] in
theorem qn : Q ≠ 0 := fun h => (g.monic.pow s).ne_zero (by rw [← g.second,h,map_zero])

omit [CharZero K] [IsAlgClosed K] in
theorem shift (a : K) : Stage r s (move a P) (move a Q) (move a R) f z J :=
  ⟨g.toData.shear (by decide) (by decide) a,g.order,
    g.level.subst (bound_x _ _) (bound_shiftY (by decide) a),
    g.gp.shift (by decide) a,g.gq.shift (by decide) a⟩

theorem full (ho : mass P (r*8) 0 = 2*(r*8)) :
    Bound (dir 2 1) P (2*↑(r*8:ℕ)) ∧ Bound (dir 2 1) Q (2*↑(s*8:ℕ)) :=
  both g.level g.gp g.orders.2 g.orders.1 g.qn ho (v := dir 2 1) (.inr ⟨rfl,rfl⟩)

theorem half (ho : mass P (r*8) 0 = r*8) :
    Bound (dir 1 (-1)) P (↑(r*8:ℕ)) ∧ Bound (dir 1 (-1)) Q (↑(s*8:ℕ)) := by
  simpa using both g.level g.gp g.orders.2 g.orders.1 g.qn ho (v := dir 1 (-1)) (.inl ⟨rfl,rfl⟩)

theorem choose (hp : Bound (inward 8 1) P (-(↑(r*8:ℕ):ℤ)))
    (hq : Bound (inward 8 1) Q (-(↑(s*8:ℕ):ℤ))) :
    ∃ L : K, L ≠ 0 ∧ (mass P (r*8) L = 2*(r*8) ∨ mass P (r*8) L = r*8) := by
  obtain ⟨L,hL⟩ := choose_root g.orders.2 rfl g.level
  by_cases hn : L = 0
  · subst L
    rcases hL with h|h
    · exact (no_zero g.equation g.jn hp hq (g.full h).1 (g.full h).2).elim
    obtain ⟨b,hb,ht⟩ := other_root g.orders.2 rfl g.level h
    exact ⟨b,hb,.inr ht⟩
  exact ⟨L,hn,hL⟩

theorem sides (hp : Bound (inward 8 1) P (-(↑(r*8:ℕ):ℤ)))
    (hq : Bound (inward 8 1) Q (-(↑(s*8:ℕ):ℤ))) :
    ∃ L d : K, L ≠ 0 ∧ Side (move L P) (r*8) L d ∧ Side (move L Q) (s*8) L d := by
  obtain ⟨L,hL,h⟩ := g.choose hp hq
  have h₀ := g.orders.2.ep
  have hm := mass_move P L g.level (by rcases h with h|h <;> omega)
  have G := g.shift L
  have hv := level_partner G.level G.orders.2 G.orders.1 G.qn
  have hp' : Bound (inward 8 1) (move (-L) (move L P)) (-(↑(r*8:ℕ):ℤ)) := by rwa [back]
  have hq' : Bound (inward 8 1) (move (-L) (move L Q)) (-(↑(s*8:ℕ):ℤ)) := by rwa [back]
  rcases h with h|h
  · obtain ⟨hb,hc⟩ := G.full (hm.trans h)
    exact ⟨L,0,hL,⟨G.gp,G.level,hp',weaken hb,.inl ⟨rfl,hb⟩⟩,
      ⟨G.gq,hv,hq',weaken hc,.inl ⟨rfl,hc⟩⟩⟩
  obtain ⟨hb,hc⟩ := G.half (hm.trans h)
  obtain ⟨d,hd,ht⟩ := other_root G.orders.2 rfl G.level (hm.trans h)
  have hs := mass_move (move L P) d G.level (by unfold mass; rw [ht]; omega)
  obtain ⟨hb',hc'⟩ := (G.shift d).half (hs.trans ht)
  exact ⟨L,d,hL,⟨G.gp,G.level,hp',hb,.inr ⟨hd,hb'⟩⟩,⟨G.gq,hv,hq',hc,.inr ⟨hd,hc'⟩⟩⟩

end Stage

end J2.ThreeFives
