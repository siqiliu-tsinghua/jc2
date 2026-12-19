module

public import J2.ThreeEightyNine.EighteenPoint
public import J2.ThreeEightyNine.EighteenFit
public import J2.Path.Crossing

/-! # Eliminating the eighteenfold point over degree 385 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine
open Polynomial Residue Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem track4 (g : Routed P Q H z 2 5 55 22 55 22 3 1 11 2 18 ⟨55,11,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨U,V,R,J,p,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  apply Eighteen.exclude Eighteen.detected p ha (ho a rfl)
  obtain ⟨L,κ,hL,hz⟩ := h.positions
  have hc := h.corners hL hz
  rw [show (Sieve.Edge.mk 55 22 3 1 11 2 18).corners 2 5 = [(1,[18])] by
    decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have ht := h.column_positions hL
  rw [ht.split,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      ((expand_ne_zero ht.pp).mpr ht.ne)),order_pow X_ne_zero,row_order_zero,natTrailingDegree_X,mul_one,
      rootMultiplicity_eq_zero (by simp [IsRoot,expand_eq_comp_X_pow,ht.nz]),add_zero,
      ← masses_total,hc.2]
  rfl

end J2.ThreeEightyNine
