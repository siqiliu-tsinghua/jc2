module

public import J2.TwoTwentyFive.Pair
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.Poles.Descent

/-! # The sevenfold column of (135,225) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {f : Polynomial K} {J z : K} {γ : ℕ}

theorem Seven.eliminate (h : Data 3 5 3 2 12 γ P Q H f J)
    (hγ : 0 < γ) (hz : f.rootMultiplicity 0 = 7)
    (hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1) : False := by
  let A : Plane K → Prop := fun U => ∃ V W, Data 3 5 3 2 12 γ U V W f J
  have hw : ∀ ⦃U⦄, A U → OuterWitness U 36 9 γ := by
    rintro U ⟨V,W,g⟩
    exact (g.seven_moments hγ (by decide) hz hs).1
  obtain ⟨U,⟨V,W,g⟩,hp⟩ := OuterWitness.lower (m := 36) (E := 9)
    (by decide) (by decide) A hw (by
      rintro U l b ⟨V,W,r⟩ hl hu
      exact ⟨_,_,r.shear hl hu b⟩) (show A P from ⟨Q,H,h⟩) hγ le_rfl h.table.first
  obtain ⟨c,hc,ht⟩ := (g.seven_moments hγ (by decide) hz hs).1.four_tilt rfl hp
  have h' := g.shear (by decide : 0 < 1) hγ c
  rcases ht.elim (fun hm => (h'.seven_moments hγ (by decide) hz hs).1.four_cap rfl hc hm)
    Or.inl with hu|q
  · exact h'.seven_regular hγ (by decide) hz hs hu
  exact pair h' hγ hz hs q

theorem second (h : Branch P Q H z 45 3 5 33 12 3 1 3 2 7) : False := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  apply Seven.eliminate (g.translate (z^3)) (by decide)
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  exact hl _ (by simpa using ht)

end J2.TwoTwentyFive
