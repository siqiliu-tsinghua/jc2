module

public import J2.Primitive.Strict
public import J2.Poles.Column

/-! # Reading the chosen nonzero root in either projection of a crossing -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
  {r s g M B u v D c k : ℕ}

theorem two_profiles (h : IsWeightedHomogeneous (mixed u v) H (D:ℤ)) :
    (col H).comp (Polynomial.X^u) = Polynomial.X^D * (row H).comp (Polynomial.X^v) := by
  rw [H.as_sum,map_sum,Polynomial.sum_comp,map_sum,Polynomial.sum_comp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have he := wt_eq_of_mem h hm
  rw [wt_mixed,← Nat.cast_mul,← Nat.cast_mul] at he
  rw [monomial_pair,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    col_x,col_y,row_x,row_y,col_C,row_C,one_pow,one_pow,mul_one,one_mul,
    Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp,← pow_mul,
    Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp,← pow_mul,
    show u*m 1 = D+v*m 0 by omega,pow_add]
  ring

variable [CharZero K] [IsAlgClosed K]

theorem Branch.col_lift (h : Branch P Q H z g r s M B u v D c k) :
    ∃ a : K, a ≠ 0 ∧ (col H).rootMultiplicity a = k := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z h.edge.pos
  have hn : w ≠ 0 := fun h₀ => h.root_ne (by rw [← hw,h₀,zero_pow h.edge.pos.ne'])
  have hr : row H ≠ 0 := profile_ne h.homogeneous (by decide : (0:Fin 2) ≠ 1)
    (by rw [mixed_one]; have := h.edge.up; omega) h.base_ne
  have hc : (row H).comp (Polynomial.X^v) ≠ 0 := by
    intro he
    have hh := order_comp_pow hr hn h.edge.pos
    rw [he,hw,h.order,Polynomial.rootMultiplicity_zero] at hh
    exact h.edge.kp.ne' hh.symm
  refine ⟨w^u,pow_ne_zero _ hn,?_⟩
  rw [← order_comp_pow h.col_ne hn h.edge.up,two_profiles h.homogeneous,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero D Polynomial.X_ne_zero) hc),
    Polynomial.rootMultiplicity_eq_zero (by
      rw [Polynomial.IsRoot,Polynomial.eval_X_pow]; exact pow_ne_zero _ hn),
    zero_add,order_comp_pow hr hn h.edge.pos,hw,h.order]

omit [IsAlgClosed K] in
theorem Branch.col_chart_at (h : Branch P Q H z g r s M B u v D c k)
    {a : K} (ha : (col H).rootMultiplicity a = k) :
    Chart (centerFace (mixed u v) (↑(r*D:ℕ)) 1 a P)
      (centerFace (mixed u v) (↑(s*D:ℕ)) 1 a Q) r s D c k := by
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  have h₁ := h.chart
  have hb := h₁.bound
  have hc : (c:ℤ) = (u:ℤ)-v := by have := h.edge.slope; have := h.edge.sum; omega
  have hm := column_source h.leading_left.bound h.leading_right.bound hj
  rw [← hc,← Nat.cast_add,← add_mul,← Nat.cast_sub hb,Int.toNat_natCast] at hm
  have hn : profile 1 H ≠ 0 := h.col_ne
  exact ⟨h₁.left,h₁.right,h₁.coprime,h₁.dp,h₁.heavy,hb,
    starts_reindex h.leading_left.bound hp hf hn ha,starts_reindex h.leading_right.bound hq hg hn ha,
    _,mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr h.edge.pos.ne'))) hJ,
    centerFace_source hm a⟩

end J2
