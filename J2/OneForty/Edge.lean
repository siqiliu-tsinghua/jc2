module

public import J2.OneForty.Eval
public import J2.Quintic.Rows

/-! # The intersection of the (1,2) and (5,−1) bounds -/

@[expose] public section
noncomputable section
namespace J2.OneForty
open MvPolynomial Cover

variable {K : Type*} [Field K] {P Q : Plane K} {e : ℕ} {a b t J : K}

theorem Piece.upper (h : Piece P e a t b) :
    Bound (dir 1 2) (result a t b e P) (↑(e*7:ℕ)) :=
  h.cyclic.back_bound.subst ((bound_x _ _).add ((bound_C _ _).mono (by decide)))
    (((bound_y _ _).add ((bound_C _ _).mono (by decide))).add
      ((((bound_x _ _).pow 2).C_mul _).mono (by decide)))

theorem Piece.next (h : Piece P 2 a t b) : (coeffX (result a t b 2 P) 1).natDegree ≤ 6 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeffX_coeff]
  by_contra hne
  have hi := h.upper _ (mem_support_iff.mpr hne)
  rw [wt_dir,idx_left,idx_right] at hi
  omega

theorem Piece.edge [CharZero K] (h : Piece P e a t b) (ha : a ≠ 0) (he : 0 < e) :
    ∃ α : K, α ≠ 0 ∧ Bound (axis 0) (result a t b e P) e ∧
      coeffX (C α * result a t b e P) e = Polynomial.X^(e*3) := by
  have hu : border (U a b) = Polynomial.C a := by simp [U]
  have hv : border (V a b) = Polynomial.C (-(a^2)⁻¹*(2*a))*Polynomial.X := by
    norm_num [V,map_ofNat]
    ring
  have hw : dir 5 (-1) 0 ≠ 0 := by decide
  have hb := probe_bound hw ha (by simp [ha]) hu hv (h.pole ha)
  have hc := probe_coeff hb hw hu hv (show wt (dir 5 (-1)) (idx e (e*3)) = (↑(2*e:ℕ):ℤ) by
    rw [wt_dir,idx_left,idx_right]; omega)
  rw [probe_clear hb le_rfl (h.pole ha),sub_self,Int.toNat_zero,pow_zero,one_mul] at hc
  have hn : (coeffX (result a t b e P) e).coeff (e*3) ≠ 0 := by
    rw [coeffX_coeff]
    intro hz
    rw [hz,zero_mul,zero_mul] at hc
    have hd := h.degree
    have hp : border (critical e (near a t b P)) ≠ 0 := by
      intro he'
      rw [he',Polynomial.natDegree_zero] at hd
      omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hp (by rw [← Polynomial.coeff_natDegree,hd,hc])
  refine ⟨_,inv_ne_zero hn,?_,?_⟩
  · intro m hm
    have h₁ := h.upper m hm
    have h₂ := hb m hm
    rw [wt_dir] at h₁ h₂
    rw [wt_axis]
    omega
  · have hh : ∀ i, i ≠ e*3 → (coeffX (result a t b e P) e).coeff i = 0 := by
      intro i hi
      rw [coeffX_coeff]
      by_contra hn'
      have h₁ := h.upper _ (mem_support_iff.mpr hn')
      have h₂ := hb _ (mem_support_iff.mpr hn')
      rw [wt_dir,idx_left,idx_right] at h₁ h₂
      omega
    rw [← vertical_C,coeffX_vertical_mul]
    conv_lhs => rhs; rw [polynomial_single hh]
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]

theorem source [CharZero K] (hp : Piece P 2 a t b) (hq : Piece Q 5 a t b)
    (ha : a ≠ 0) (hj : J ≠ 0) (he : localJac 14 35 P Q = C J*x K^44) :
    ∃ j : K, ∃ L : Polynomial K, j ≠ 0 ∧ L.natDegree = 1 ∧
      jac (result a t b 2 P) (result a t b 5 Q) = C j*(x K^2-vertical L) := by
  have hh := hp.cyclic.source hq.cyclic (by decide) he (j := 1) rfl
  have hn := pow_ne_zero 2 ha
  refine ⟨-J/(2:ℕ)*(a^2)⁻¹,-Polynomial.C (a^2)*(Polynomial.X+Polynomial.C (β a b)),
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hj) (by norm_num)) (inv_ne_zero hn),?_,?_⟩
  · rw [neg_mul,Polynomial.natDegree_neg,Polynomial.natDegree_C_mul hn,Polynomial.natDegree_X_add_C]
  · have hc : jac (x K+C t) (offset a b) = 1 := by simp [jac,offset,x,y]
    rw [result,result,change,jac_subst,hc,mul_one,hh,pow_one,map_mul,subst_C,subst_y,
      map_mul,offset,map_mul,map_neg,map_add,vertical_C,vertical_X,vertical_C]
    have h₁ : C (a^2)⁻¹*C (a^2) = (1:Plane K) := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
    linear_combination -C (-J/(2:ℕ))*(y K+C (β a b))*h₁

end J2.OneForty
