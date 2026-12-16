module

public import J2.SevenTen.Mixed
public import J2.SevenTen.Pair
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # The three necessary coefficient alternatives at the tenfold root -/

@[expose] public section
noncomputable section
namespace J2.SevenTen
open Polynomial Residue Poles Moment

variable {K : Type*} [Field K] {P Q R A B U V Z : Plane K}
    {f g M W : K[X]} {J a b z w : K} {m n k j i γ : ℕ}

def Required (A B : Plane K) : Prop :=
  entry B 6 7 = 0 ∨ (entry A 4 4 = 0 ∧
    (entry A 5 0 = 0 ∨ entry A 4 3*entry B 8 1 = entry A 5 0*entry B 7 4))

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem Frame.shift (h : Frame P Q R f J γ) (hi : 0 < i) (hi' : i ≤ γ) (a : K) :
    Frame (subst (x K) (shiftY i a) P) (subst (x K) (shiftY i a) Q)
      (subst (x K) (shiftY i a) R) f J γ :=
  ⟨h.shear hi hi' a,h.origin,h.simple⟩

theorem Frame.condition (h : Frame P Q R f J γ) (hγ : 0 < γ) :
    ∃ U V T A B, Frame U V T f J γ ∧ Rows U V A B ∧ Required A B := by
  by_cases hz : ∃ U V T, Frame U V T f J γ ∧ entry T 6 59 = 0
  · obtain ⟨U,V,T,g,he⟩ := hz
    obtain ⟨A,B,s,ht⟩ := g.rows hγ
    exact ⟨U,V,T,A,B,g,s,.inl (ht.trans he)⟩
  let C : Plane K → Prop := fun U => ∃ V T, Frame U V T f J γ
  have hw : ∀ ⦃U⦄, C U → OuterWitness U 60 15 γ := by
    rintro U ⟨V,T,g⟩
    have ho := g.origin
    exact g.witness hγ (by decide) (by decide) (by decide) (z := 0) (by omega) (by omega)
      (fun he => hz ⟨U,V,T,g,he⟩)
  obtain ⟨U,⟨V,T,g⟩,hp⟩ := OuterWitness.lower (m := 60) (E := 15)
    (by decide) (by decide) C hw (by
      rintro U l a ⟨V,T,g⟩ hl hu
      exact ⟨_,_,g.shift hl hu a⟩) (show C P from ⟨Q,R,h⟩) hγ le_rfl h.table.first
  obtain ⟨a,ha,ht⟩ := (hw (show C U from ⟨V,T,g⟩)).four_tilt rfl hp
  have h' := g.shift (by decide : 0 < 1) hγ a
  obtain ⟨A,B,s,_⟩ := h'.rows hγ
  refine ⟨_,_,_,A,B,h',s,.inr ?_⟩
  have hw' := hw (show C (tilt a U) from ⟨_,_,h'⟩)
  rcases ht.elim (hw'.four_cap rfl ha) Or.inl with hb|hb
  · obtain ⟨hc,hd⟩ := h'.mixed s hγ hb
    exact ⟨hc,.inr hd⟩
  obtain ⟨hc,hd⟩ := h'.pair s hb
  exact ⟨hc,.inl hd⟩

theorem input {H : Plane K} (h : Branch P Q H z 45 5 7 33 12 3 1 3 2 10) :
    ∃ (U V T A B : Plane K) (f : K[X]) (j : K),
      Frame U V T f j 4 ∧ Rows U V A B ∧ Required A B := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  have hs := Frame.mk (g.translate (z^3)) (by
      rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hz]) (by
    intro t ht
    rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
    exact hl _ (by simpa using ht))
  obtain ⟨U,V,T,A,B,u,s,e⟩ := hs.condition (by decide)
  exact ⟨U,V,T,A,B,_,_,u,s,e⟩

end J2.SevenTen
