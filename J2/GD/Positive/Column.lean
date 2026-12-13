module

public import J2.GD.Sieve

/-! # One position polynomial for both projections of the crossing -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
  {g r s M B u v D c k e j : ℕ} {L κ : Polynomial K}

theorem Branch.row_ne (h : Branch P Q H z g r s M B u v D c k) : row H ≠ 0 :=
  profile_ne h.homogeneous (by decide : (0:Fin 2) ≠ 1)
    (by rw [mixed_one]; have := h.edge.up; omega) h.base_ne

theorem Branch.same_projections (h : Branch P Q H z g r s M B u v D c k) :
    expand K u (GD.unitLeading (col H)) = X^D*expand K v (GD.unitLeading (row H)) := by
  have hh : expand K u (col H) = X^D*expand K v (row H) := by
    rw [expand_eq_comp_X_pow,expand_eq_comp_X_pow,mixed_projections h.homogeneous]
  have ht := congrArg leadingCoeff hh
  rw [leadingCoeff_expand h.edge.up,leadingCoeff_mul,(monic_X_pow D).leadingCoeff,one_mul,
    leadingCoeff_expand h.edge.pos] at ht
  rw [GD.unitLeading,GD.unitLeading,ht,map_mul,map_mul,expand_C,expand_C,hh,mul_assoc]

theorem Branch.column_positions (h : Branch P Q H z g r s M B u v D c k)
    (ho : GD.Positions c D u j e (row H) L κ) :
    Orbits (GD.unitLeading (col H)) L v (B-v*L.natDegree) := by
  have hm := ho.orbits.total
  rw [GD.unit_degree h.row_ne,h.row_degree] at hm
  have he : u*B = D+v*e+u*(v*L.natDegree) := by
    have hx := h.edge.weight
    have hd := h.edge.dp
    have hy : u*B = D+v*M := by omega
    rw [hy,hm]
    ring
  have hd : u*(B-v*L.natDegree) = D+v*e := by rw [Nat.mul_sub,he,Nat.add_sub_cancel]
  refine ⟨h.edge.pos,ho.orbits.nz,expand_injective h.edge.up ?_⟩
  rw [h.same_projections,ho.orbits.split,map_mul,map_mul,map_pow,map_pow,
    expand_X,expand_X,← pow_mul,← pow_mul,expand_expand,expand_expand,Nat.mul_comm v u,
    ← mul_assoc,← pow_add,hd]

theorem Branch.column_mass (h : Branch P Q H z g r s M B u v D c k)
    (ho : GD.Positions c D u j e (row H) L κ) :
    (col H).rootMultiplicity 0 = B-v*L.natDegree := by
  simpa only [GD.unit_order h.col_ne] using (h.column_positions ho).order_zero

theorem Branch.orbit_order [CharZero K] (h : Branch P Q H z g r s M B u v D c k)
    (ho : GD.Positions c D u j e (row H) L κ)
    {a : K} (ha : a ≠ 0) : (col H).rootMultiplicity a = L.rootMultiplicity (a^v) := by
  simpa only [GD.unit_order h.col_ne] using (h.column_positions ho).order ha

end J2
