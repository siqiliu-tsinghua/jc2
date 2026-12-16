module

public import J2.Differential.Four
public import J2.Path.Covered
public import J2.ThreeTwentyThree.Table

/-! # Exclusion of the four triple satellites in degree 320 -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem satellites (g : Routed P Q H z 3 4 60 20 60 20 5 1 40 4 12 ⟨60,10,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨U,V,_,_,t,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.corners ho hz
  rw [show (Sieve.Edge.mk 60 20 5 1 40 4 12).corners 3 4 = [(0,[12])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hh
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 8 := by
    rw [(h.column_positions ho).order_zero,← Opposite.masses_total,hh.2]
    rfl
  have h₁ : (GD.unitLeading (col H)).rootMultiplicity (z^5) = 12 := by
    rw [(h.column_positions ho).order (pow_ne_zero 5 h.root_ne),pow_one,hz]
  obtain ⟨P',Q',u,hp⟩ := Differential.lower t.toFace h₁ (by decide : 2 ≤ 6) t.table.first
  exact Differential.contradict u (pow_ne_zero 5 h.root_ne) h₀ h₁ hp

end J2.ThreeTwentyThree
