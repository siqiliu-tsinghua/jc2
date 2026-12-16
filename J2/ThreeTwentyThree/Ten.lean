module

public import J2.TenSplit.End
public import J2.Path.Covered
public import J2.Poles.DataLevel
public import J2.ThreeTwentyThree.Table

/-! # A tenfold centre and a double centre at ratio three to five -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem ten (g : Routed P Q H z 3 5 48 16 48 16 4 1 16 3 10 ⟨48,16,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨U,V,_,_,t,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.corners ho hz
  rw [show (Sieve.Edge.mk 48 16 4 1 16 3 10).corners 3 5 = [(0,[10,2])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hh
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 4 := by
    rw [(h.column_positions ho).order_zero,← Opposite.masses_total,hh.2]
    rfl
  have h₁ : (GD.unitLeading (col H)).rootMultiplicity (z^4) = 10 := by
    rw [(h.column_positions ho).order (pow_ne_zero 4 h.root_ne),pow_one,hz]
  obtain ⟨w,hw,hm⟩ := Cluster.realize h.col_ne (h.column_positions ho)
    (show 2 ∈ Opposite.masses L by simp [hh.2])
  obtain ⟨_,_,_,u⟩ := t.reduce_level (by decide : 0 < 1) (by decide) rfl (by decide)
    (by omega) (by omega) (by intro i hi hi'; omega)
  exact TenSplit.exclude u.toFace (pow_ne_zero 4 h.root_ne) hw h₀
    ((GD.unit_order h.col_ne w).trans hm) h₁ u.table.first

end J2.ThreeTwentyThree
