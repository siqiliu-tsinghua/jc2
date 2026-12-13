module

public import J2.Crossing.Direct
public import J2.Local.Deflate
public import J2.Transfer.Mixed

/-! # The column projection for arbitrary positive denominator -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
  {g r s M B u v D c k : ℕ}

open MvPolynomial in
theorem mixed_projections (h : IsWeightedHomogeneous (mixed u v) H (D:ℤ)) :
    (col H).comp (Polynomial.X^u) = Polynomial.X^D*(row H).comp (Polynomial.X^v) := by
  rw [H.as_sum,map_sum,Polynomial.sum_comp,map_sum,Polynomial.sum_comp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have he := wt_eq_of_mem h hm
  rw [wt_mixed,← Nat.cast_mul,← Nat.cast_mul] at he
  rw [monomial_pair,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    col_x,col_y,row_x,row_y,col_C,row_C,one_pow,one_pow,mul_one,one_mul,
    Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp,
    Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp,← pow_mul,
    ← pow_mul,show u*m 1 = D + v*m 0 by omega,pow_add]
  ring

open Polynomial in
theorem Branch.col_mark [CharZero K] [IsAlgClosed K]
    (h : Branch P Q H z g r s M B u v D c k) :
    ∃ t : K, t ≠ 0 ∧ (col H).rootMultiplicity t = k := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z h.edge.pos
  have hn : w ≠ 0 := fun he => h.root_ne (by rw [← hw,he,zero_pow h.edge.pos.ne'])
  have hm : row H ≠ 0 := profile_ne h.homogeneous (by decide : (0:Fin 2) ≠ 1)
    (by rw [mixed_one]; have := h.edge.up; omega) h.base_ne
  have hh : (row H).comp (X^v) ≠ 0 := by
    rw [← expand_eq_comp_X_pow]
    exact (map_ne_zero_iff _ (expand_injective h.edge.pos)).mpr hm
  refine ⟨w^u,pow_ne_zero _ hn,?_⟩
  rw [← order_comp_pow h.col_ne hn h.edge.up,mixed_projections h.homogeneous,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero D X_ne_zero) hh),
    rootMultiplicity_eq_zero (by rw [IsRoot,eval_X_pow]; exact pow_ne_zero _ hn),
    zero_add,order_comp_pow hm hn h.edge.pos,hw,h.order]

open Polynomial in
theorem expand_contract_of_support {f : Polynomial K} (hv : 0 < v)
    (h : ∀ i : ℕ, f.coeff i ≠ 0 → v ∣ i) :
    f = expand K v (contract v f) := by
  ext i
  rw [coeff_expand hv,coeff_contract hv.ne']
  split <;> rename_i hi
  · rw [Nat.div_mul_cancel hi]
  · exact by_contra fun hn => hi (h i hn)

theorem Branch.rev_col (h : Branch P Q H z g r s M B u v D c k) :
    (col H).reverse = Polynomial.expand K v (Polynomial.contract v (col H).reverse) := by
  apply expand_contract_of_support h.edge.pos
  intro i hi
  have hil : i ≤ B := (Polynomial.le_natDegree_of_ne_zero hi).trans
    ((Polynomial.reverse_natDegree_le _).trans_eq h.col_degree)
  rw [Polynomial.coeff_reverse,h.col_degree,Polynomial.revAt_le hil] at hi
  obtain ⟨m,hm,he⟩ := profile_hit (i := 1) hi
  have hw := wt_eq_of_mem h.homogeneous hm
  rw [wt_mixed,h.edge.cast_weight,he,Nat.cast_sub hil] at hw
  apply h.edge.primitive.symm.dvd_of_dvd_mul_left
  have hd : (v:ℤ) ∣ (u:ℤ)*i := ⟨(M:ℤ)-m 0,by linear_combination -hw⟩
  exact_mod_cast hd

end J2
