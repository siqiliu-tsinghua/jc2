module

public import J2.FivePlace.Exclude
public import J2.Path.Apply

/-! # The two fivefold patterns at a crossing with four additional horizontal units -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem fourteenth (g : Routed P Q H z 4 5 48 12 44 12 4 1 4 3 5 ⟨44,4,[]⟩) : False := by
  have w := g.centered.toNormal
  obtain ⟨U,V,f,W,J,h,hp,hr,ho⟩ := principal_with_orders g.toBranch w rfl (n := 16)
    rfl (.inl (by decide))
  obtain ⟨t,ht,hm⟩ := principal_place g.toBranch w (by decide) h.top h.poly.origin ho
  apply FivePlace.lower h hp ht hm
  intro b hb
  rw [hr,← GD.unit_order g.col_ne] at hb ⊢
  by_cases he : b+z^4 = 0
  · rw [he] at hb
    have := (Cover.positive_zero g.toBranch).2
    omega
  obtain ⟨L,κ,hL,hz⟩ := g.positions
  have hh := g.column_positions hL
  rw [hh.order he,pow_one] at hb ⊢
  have hmem := (Opposite.masses_mem L).mpr
    ⟨_,(GD.root_mem hh.ne).mpr (Nat.zero_lt_of_lt hb),rfl⟩
  have hc := List.all_eq_true.mp (show ((Sieve.Edge.mk 44 12 4 1 4 3 5).corners 4 5).all
      (fun t => t.2.all (fun k => decide (k = 1 ∨ k = 5))) = true by decide +kernel)
    _ (g.corners hL hz)
  have := of_decide_eq_true (List.all_eq_true.mp hc _ hmem)
  omega

end J2.ThreeHundred
