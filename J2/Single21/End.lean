module

public import J2.Single21.Twenty
public import J2.Single21.Four.End
public import J2.Single21.Eight.End

/-! # All five positive charts of 336-224-322 -/

@[expose] public section
noncomputable section
namespace J2.Single21
open Cover

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {h : ℕ} {u v b w J z : K}

theorem Table.impossible (t : Table h P Q u v b w J) : False := by
  have hs := t.system
  rcases t.mode with rfl|rfl|rfl
  · exact twenty hs
  · obtain ⟨_,hd⟩ := hs.data (.inr rfl)
    exact Eight.exclude hd
  obtain ⟨_,hd⟩ := hs.data (.inl rfl)
  exact Four.exclude hd

theorem exclude (g : Routed P Q H z 2 3 84 28 84 28 4 1 28 3 21 ⟨84,28,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := input g
  obtain ⟨_,_,_,_,_,t⟩ := h.reduce
  exact t.impossible

end J2.Single21
