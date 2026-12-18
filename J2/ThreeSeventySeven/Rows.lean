module

public import J2.ThreeSeventySeven.Table
public import J2.HorizontalStep.Filter

/-! # Eliminating light horizontal orders 15 and 9 -/

@[expose] public section
noncomputable section
namespace J2.ThreeSeventySeven
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}
open Sieve Opposite

theorem sixteen (g : Routed P Q H z 2 3 100 25 60 25 5 2 5 3 9 ⟨60,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hm := h.mem_rows g.centered g.toBranch (by decide) (lo := 375) (hi := 377)
    (by decide) (by decide)
  have hv : HorizontalStep.rows (afterNine 375 377) 2 3 100 25 60 (denominator 5 3) = [] := by
    rw [to377]; decide +kernel
  exact List.not_mem_nil (hv ▸ hm : masses (row T) ∈ [])

theorem other_rows {T : Plane K} {r k : ℕ} (h : Horizontal P Q T r 5 60 15)
    (g : Routed P Q H z r 5 60 15 42 15 3 1 3 2 k ⟨42,3,[]⟩)
    (hr : r = 3 ∨ r = 4) (t : K) (ht : t ≠ 0) : (row T).rootMultiplicity t ≤ 6 := by
  have hm := h.mem_rows g.centered g.toBranch (by decide) (lo := 375) (hi := 377)
    (by decide) (by decide)
  have hv : HorizontalStep.rows (afterNine 375 377) r 5 60 15 42 (denominator 3 2) =
      [[42,6,6,6]] := by
    rw [to377]; rcases hr with rfl|rfl <;> decide +kernel
  change masses (row T) ∈ HorizontalStep.rows _ _ _ _ _ 42 _ at hm
  rw [hv,List.mem_singleton] at hm
  by_contra! hn
  have hu := (masses_mem (row T)).mpr
    ⟨t,(GD.root_mem h.ne).mpr (by omega : 0 < (row T).rootMultiplicity t),rfl⟩
  have hh := Cover.two_orders h.ne ht
  rw [h.order_zero g.centered,h.degree] at hh
  change (row T).rootMultiplicity t + 42 ≤ 60 at hh
  simp [hm] at hu
  omega

end J2.ThreeSeventySeven
