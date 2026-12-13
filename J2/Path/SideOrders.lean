module

public import J2.OneFortyFour.Column

/-! # Bounding nonzero root orders by the lattice length of an intermediate edge -/

@[expose] public section
noncomputable section
namespace J2.PositiveSide
open Polynomial

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
    {r s g M B p q u v l D c : ℕ} (h : PositiveSide P Q H r s g M B p q u v l D c)
include h

theorem col_supported : GD.Supported v B (col H) := by
  intro i hi
  obtain ⟨m,hm,rfl⟩ := profile_hit (i := 1) hi
  have hx := h.hx.bound _ hm
  have hy := h.hy.bound _ hm
  rw [wt_axis] at hx hy
  have ht := (wt_eq_of_mem h.homogeneous hm).trans h.weight
  rw [wt_mixed] at ht
  obtain ⟨n,_,hn⟩ := primitive_step h.primitive h.up' ht (by omega) (by omega)
  exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨n,by omega⟩

theorem col_order_le [CharZero K] (hz : z ≠ 0) : (col H).rootMultiplicity z ≤ l := by
  obtain ⟨L,hL⟩ := h.col_supported.orbits h.vp' h.col_ne
  have hd := hL.total
  rw [h.col_degree,h.col_zero,h.rise] at hd
  have he : l = L.natDegree := Nat.mul_left_cancel h.vp' (Nat.add_left_cancel hd)
  rw [hL.order hz,he]
  exact order_le_degree _ _

end J2.PositiveSide
