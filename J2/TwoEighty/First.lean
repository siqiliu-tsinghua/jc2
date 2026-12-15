module

public import J2.Thirteen.Angle
public import J2.Path.Crossing

/-! # Eliminating all reverse labels of the thirteenfold point in degree 280 -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H G R : Plane K} {f : Polynomial K}
    {J z a b c d t u v : K} {k r s p i : ℕ}
open Opposite

theorem first [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 56 2 5 40 16 3 1 8 2 13) :
    False := by
  obtain ⟨U,V,R,J,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  apply Thirteen.exclude g ha (ho a rfl)
  obtain ⟨L,κ,hL,hz⟩ := h.positions
  have hc := h.corners hL hz
  rw [show (Sieve.Edge.mk 40 16 3 1 8 2 13).corners 2 5 = [(1,[13])] by
    decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have ht := h.column_positions hL
  rw [ht.split,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      ((expand_ne_zero ht.pp).mpr ht.ne)),order_pow X_ne_zero,row_order_zero,natTrailingDegree_X,mul_one,
      rootMultiplicity_eq_zero (by simp [IsRoot,expand_eq_comp_X_pow,ht.nz]),add_zero,
      ← masses_total,hc.2]
  rfl

end J2.TwoEighty
