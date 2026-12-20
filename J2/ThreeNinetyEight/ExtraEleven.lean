module

public import J2.ThreeNinetyEight.Table
public import J2.Orbit363.Quint
public import J2.LightRows.Doubles

/-! # Eleven double-root tests with the additional horizontal root of order eleven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ExtraEleven
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} {k : ℕ}

open PairColumns LightRows

theorem no_doubles (g : Routed P Q H z 2 3 99 33 88 33 11 4 11 7 k ⟨88,11,[]⟩)
    (r : DoubleTests.Roots (GD.unitLeading (col H))) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hs := light h g.centered (by decide) (lo := 396) (hi := 398)
    (by decide) (by decide) (d := 11) (by rw [Sieve.to398]; decide +kernel)
  obtain ⟨U,V,J,hf,ht⟩ := series g.toBranch (h.minimal.horizontal h.left)
    (by decide) (e := 22) rfl
  apply r.exclude hf rfl (by decide) (by decide) (by decide)
    (l := 11) (by decide) (by decide +kernel)
    (a := 16) (b := 3) (by decide) (.inl rfl) rfl rfl
    (i := 16) rfl (N := 1024) (by decide) (by decide) (by decide)
  exact tests (m := 88) h (h.order_zero g.centered) hs ht (by decide) (by decide)
    (k := 3) (by decide) (by decide) (by decide)
    (fun _ _ {_ _} hp => double_delay hf r.small (by decide) (by decide) (by decide)
      (by decide +kernel) (a := 16) (b := 3) (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide) hp)
    (by intro j hj; omega)

theorem quint (g : Routed P Q H z 2 3 99 33 88 33 11 4 11 7 k ⟨88,11,[]⟩)
    (hk : k = 2 ∨ k = 5) :
    ∃ A : K[X], ∃ x : K, Orbit363.Quint (GD.unitLeading (col H)) A x := by
  obtain ⟨ha,hb⟩ := Cover.positive_zero g.toBranch
  obtain ⟨_,_,_,_,_,hf⟩ := Cover.face_coordinates g.toBranch
  exact Orbit363.quint_of_doubles g.toBranch hk (by omega) hf.degree (no_doubles g)

end J2.ThreeNinetyEight.ExtraEleven
