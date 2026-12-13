module

public import J2.Parabolic.Eval

/-! # Recovering degree from the pole at the chosen centre -/

@[expose] public section
noncomputable section
namespace J2.Parabolic
open MvPolynomial TwoRoots

variable {K : Type*} [Field K] {P Q T U R : Plane K} {e n : ℕ} {a t : K}

theorem pole_clear (h : atPair (base K) (embed K U/embed K (x K)) (embed K R) T =
    (embed K (x K)^e)⁻¹*embed K P)
    (ht : Bound (axis 0) T n) (hle : e ≤ n) :
    clearX T U R n = x K^(n-e)*P := by
  apply inj K
  rw [clearX_at _ _ _ ht,h,map_mul,map_pow]
  have hh := sx_ne K
  have he : embed K (x K)^(n-e)*embed K (x K)^e = embed K (x K)^n := by
    rw [← pow_add,Nat.sub_add_cancel hle]
  rw [← he]
  field_simp

theorem clear_border (T U R : Plane K) (n : ℕ) :
    border (clearX T U R n) = border U^n*(coeffX T n).comp (border R) := by
  rw [clearX,map_sum,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  · simp [border_subY]
  intro i hi hn
  have hh : n-i ≠ 0 := by have := Finset.mem_range.mp hi; omega
  simp [hh]

theorem pole_bound (h : atPair (base K) (embed K U/embed K (x K)) (embed K R) T =
    (embed K (x K)^e)⁻¹*embed K P)
    (hu : border U ≠ 0) (hr : (border R).natDegree = 1) : Bound (axis 0) T e := by
  by_cases hn : T = 0
  · rw [hn]; exact bound_zero _ _
  obtain ⟨b,ht⟩ := top_exists (axis 0) hn
  obtain ⟨m,hm,he⟩ := ht.realized
  rw [wt_axis] at he
  subst b
  apply ht.bound.mono
  by_contra! hh
  have hz := congrArg border (pole_clear h ht.bound (by omega))
  rw [clear_border,map_mul,map_pow,border_x,zero_pow (by omega : m 0-e ≠ 0),zero_mul] at hz
  have hc := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hu)
  have he := (Polynomial.comp_eq_zero_iff.mp hc).resolve_right (by
    rintro ⟨_,hr'⟩
    rw [hr',Polynomial.natDegree_C] at hr
    contradiction)
  have h₁ := coeffX_coeff T (m 0) (m 1)
  rw [he,Polynomial.coeff_zero,entry,idx_eta] at h₁
  exact mem_support_iff.mp hm h₁.symm

theorem Piece.edge [CharZero K] (h : Piece P e a t) (ha : a ≠ 0) :
    Bound (axis 0) (transformed a t e P) e ∧ (coeffX (transformed a t e P) e).natDegree = 4*e := by
  have hu : border (W a) = Polynomial.C a := by simp [W]
  have hr : (border (V a)).natDegree = 1 := by
    have hi : border (V a) = Polynomial.C (-(a^2)⁻¹*(2*a))*Polynomial.X := by
      norm_num [V,map_ofNat]
      ring
    rw [hi,Polynomial.natDegree_C_mul (by simp [ha]),Polynomial.natDegree_X]
  have hb := pole_bound (h.pole ha) (by rw [hu]; exact Polynomial.C_ne_zero.mpr ha) hr
  refine ⟨hb,?_⟩
  have hc := congrArg border (pole_clear (h.pole ha) hb le_rfl)
  rw [clear_border,hu,← map_pow,Nat.sub_self,pow_zero,one_mul] at hc
  have hh := h.degree
  rw [← hc,Polynomial.natDegree_C_mul (pow_ne_zero _ ha),Polynomial.natDegree_comp,hr,mul_one] at hh
  exact hh

end J2.Parabolic
