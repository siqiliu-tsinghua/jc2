module

public import J2.Local.Pure
public import J2.Univariate.Change

/-! # Keeping the second coordinate on a crossing with v = 1 -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K}
  {g r s M B u v D c k : ℕ} {z : K}

section
open MvPolynomial

theorem Branch.col_degree (h : Branch P Q H z g r s M B u v D c k) :
    (col H).natDegree = B := by
  have hr := h.degrees.left_pos
  have hv := h.edge.pos
  have ht := profile_top h.homogeneous (by decide : (1:Fin 2) ≠ 0)
    (by rw [mixed_zero]; omega) h.base_ne
  obtain ⟨α,_,hα,_,he,_⟩ := h.powers
  have h₁ := (ht.pow r).C_mul hα
  rw [← he] at h₁
  have h₂ := h.crossing.height
  rw [← h.leading_left.unique h.crossing.top] at h₂
  have hh := h₁.unique h₂
  rw [← Nat.cast_mul] at hh
  exact Nat.mul_left_cancel hr (Nat.cast_injective hh)

/-- On a homogeneous line, the two projections are related by a power map. -/
theorem mixed_col_eq (h : IsWeightedHomogeneous (mixed u 1) H (D:ℤ)) :
    (col H).comp (Polynomial.X^u) = Polynomial.X^D * row H := by
  rw [H.as_sum,map_sum,Polynomial.sum_comp,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have he := wt_eq_of_mem h hm
  rw [wt_mixed,one_mul,← Nat.cast_mul] at he
  rw [monomial_pair,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    col_x,col_y,row_x,row_y,col_C,row_C,one_pow,one_pow,mul_one,one_mul,
    Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp,← pow_mul,
    show u*m 1 = D + m 0 by omega,pow_add]
  ring

end

theorem Branch.col_order [CharZero K] (h : Branch P Q H z g r s M B u 1 D c k) :
    (col H).rootMultiplicity (z^u) = k := by
  have hn := profile_ne h.homogeneous (by decide : (1:Fin 2) ≠ 0)
    (by norm_num) h.base_ne
  have hm := profile_ne h.homogeneous (by decide : (0:Fin 2) ≠ 1)
    (by rw [mixed_one]; have := h.edge.up; omega) h.base_ne
  rw [profile_zero] at hm
  have hh : MvPolynomial.IsWeightedHomogeneous (mixed u 1) H (D:ℤ) := by
    simpa using h.homogeneous
  change col H ≠ 0 at hn
  rw [← order_comp_pow hn h.root_ne h.edge.up,mixed_col_eq hh,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero D Polynomial.X_ne_zero) hm),
    Polynomial.rootMultiplicity_eq_zero (by
      rw [Polynomial.IsRoot,Polynomial.eval_X_pow]; exact pow_ne_zero _ h.root_ne),
    zero_add,h.order]

section
open Polynomial

theorem Branch.col_shape [CharZero K] (h : Branch P Q H z g r s M B u 1 D c k)
    (hk : B = k+1) :
    ∃ α : K, α ≠ 0 ∧ col H = C α * (X * (X-C (z^u))^k) := by
  have hn : col H ≠ 0 := profile_ne h.homogeneous (by decide : (1:Fin 2) ≠ 0)
    (by norm_num) h.base_ne
  have hx : X ∣ col H := by
    rw [X_dvd_iff]
    by_contra h₀
    obtain ⟨m,hm,he⟩ := profile_hit (i := 1) h₀
    have h₁ := wt_eq_of_mem h.homogeneous hm
    rw [wt_mixed] at h₁
    have := h.edge.dp
    simp only [Nat.cast_one,one_mul,he,Nat.cast_zero,mul_zero] at h₁
    omega
  obtain ⟨f,hf⟩ := hx
  have hne : f ≠ 0 := fun he => hn (by rw [hf,he,mul_zero])
  have hd := h.col_degree
  rw [hf,natDegree_mul X_ne_zero hne,natDegree_X] at hd
  have he := h.col_order
  rw [hf,rootMultiplicity_mul (mul_ne_zero X_ne_zero hne),
    rootMultiplicity_eq_zero (show ¬(X : Polynomial K).IsRoot (z^u) from
      by rw [IsRoot,eval_X]; exact pow_ne_zero _ h.root_ne),zero_add] at he
  obtain ⟨α,hα,he'⟩ := full_multiplicity hne (by omega : f.natDegree = k) he
  exact ⟨α,hα,by rw [hf,he']; ring⟩

end
end J2
