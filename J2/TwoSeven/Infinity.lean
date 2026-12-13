module

public import J2.TwoSeven.Horizontal
public import J2.Transfer.Infinity

/-! # A simultaneous regular chart at infinity -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open Light Residue

variable {K : Type*} [Field K] {P Q T H : Plane K} {t z : K}

theorem regular [CharZero K] [IsAlgClosed K]
    (g : Both P Q T t) (h : Branch P Q H z 64 2 3 28 8 4 1 4 3 7) :
    ∃ p : Polynomial K, Deep 8 128 (translateY p (atInfinity 128 P)) ∧
      Deep 8 192 (translateY p (atInfinity 192 Q)) := by
  have hp : Top (axis 1) P 16 := g.h.minimal.horizontal g.h.left
  have hq : Top (axis 1) Q 24 := g.h.minimal.horizontal_right g.h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  obtain ⟨hs,hd,_⟩ := g.top
  have ha := pow_ne_zero n hs
  obtain ⟨hw,he⟩ := g.poles h hr ha
  have hb : Bound (dir 1 1) P (↑(128:ℕ)) := total_bound h.degrees.left
  have hb' : Bound (dir 1 1) Q (↑(192:ℕ)) := total_bound h.degrees.right
  have hh := hr.infinity_common hp.bound (by decide) ha hs hw g.h.minimal.keller
    hb (by rw [hd]) (by decide : 0 < 7) rfl he
  obtain ⟨p,_,hp',hq'⟩ := common_infinity g.h.minimal.keller hb hb' hp.bound hs
    (by rw [hd]) (by decide) (by decide : 2 ≤ 8) rfl hh
  exact ⟨p,hp',hq'⟩

end J2.TwoSeven
