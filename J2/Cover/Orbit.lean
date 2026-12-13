module

public import J2.Cover.Full
public import J2.Poles.Angle

/-! # A single distinguished orbit and the degree left for other poles -/

@[expose] public section
noncomputable section
namespace J2.Cover
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H : Plane K} {z t : K}
  {u v e D c M B g k r s : ℕ} {f L : Polynomial K}

theorem two_orders (hf : f ≠ 0) (h : z ≠ t) :
    f.rootMultiplicity z+f.rootMultiplicity t ≤ f.natDegree := by
  obtain ⟨p,hp,hz⟩ := order_factor hf z
  have hn := pow_ne_zero (f.rootMultiplicity z) (X_sub_C_ne_zero z)
  have hp' : p ≠ 0 := fun hh => hz (by rw [hh,eval_zero])
  have ht : f.rootMultiplicity t = p.rootMultiplicity t := by
    conv_lhs => arg 2; rw [hp]
    rw [rootMultiplicity_mul (mul_ne_zero hn hp'),rootMultiplicity_eq_zero
      (by simp [IsRoot,sub_ne_zero.mpr h.symm]),zero_add]
  have hd := congrArg natDegree hp
  rw [natDegree_mul hn hp',natDegree_pow,natDegree_X_sub_C,mul_one] at hd
  rw [ht,hd]
  exact Nat.add_le_add_left (order_le_degree p t) _

theorem orbit [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g r s M B u v D c k) :
    ∃ x : K, x ≠ 0 ∧
      (∀ t, t^v = x^v → (GD.unitLeading (col H)).rootMultiplicity t = k) ∧
      ∀ t : K, t ≠ 0 → t^v ≠ x^v →
        v*((GD.unitLeading (col H)).rootMultiplicity t+k) ≤ B := by
  obtain ⟨L,_,ho,hl⟩ := h.positions
  have hh := h.column_positions ho
  have hd := hh.total
  rw [GD.unit_degree h.col_ne,h.col_degree] at hd
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (z^u) h.edge.pos
  have hn : x ≠ 0 := fun h₀ => pow_ne_zero u h.root_ne (by rw [← hx,h₀,zero_pow h.edge.pos.ne'])
  refine ⟨x,hn,fun t ht => ?_,fun t ht hh' => ?_⟩
  · have ht' : t ≠ 0 := fun hz => pow_ne_zero v hn (by rw [← ht,hz,zero_pow h.edge.pos.ne'])
    rw [hh.order ht',ht,hx,hl]
  · have hd' := two_orders hh.ne hh'
    rw [hx,hl] at hd'
    rw [hh.order ht]
    exact (Nat.mul_le_mul_left _ hd').trans (by omega)

theorem positive_zero (h : Branch P Q H z g r s M B u v D c k) :
    0 < (GD.unitLeading (col H)).rootMultiplicity 0 ∧
      c*(GD.unitLeading (col H)).rootMultiplicity 0 ≤ D := by
  rw [GD.unit_order h.col_ne]
  exact ⟨Nat.pos_of_mul_pos_left (h.edge.dp.trans_le h.col_zero.1),h.col_zero.2⟩

end J2.Cover
