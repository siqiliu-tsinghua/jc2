module

public import J2.TwoRoots.Linear
public import J2.Lower.Diagonal
public import J2.Poles.Column

/-! # The small horizontal coefficients before the two-root substitution -/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {P Q H : Plane K}
  {z : K} {g M D k q : ℕ}

theorem corner (h : Branch P Q H z g 2 3 M D 4 1 D 3 k)
    (hd : D+1 = 4*q) (hk : k+1 = 3*q) : idx 2 (2*q) ∈ P.support := by
  have hg : Gaps 1 (col H) := fun _ _ _ _ h => h
  have hm := hg.mass h.col_ne (pow_ne_zero 4 h.root_ne)
  rw [h.col_degree,h.col_order] at hm
  have h₀ : (col H).natTrailingDegree = q := by
    rw [← row_order_zero]
    have := h.col_zero
    omega
  obtain ⟨α,_,hα,_,he,_⟩ := h.powers
  have ht : Top (-axis 1) H (-(q:ℤ)) := by
    rw [← h₀]
    exact profile_bottom h.homogeneous (by decide : (1:Fin 2) ≠ 0) (by norm_num) h.base_ne
  have hb := (ht.pow 2).C_mul hα
  rw [← he] at hb
  obtain ⟨m,hm,hw⟩ := hb.realized
  obtain ⟨hm,he'⟩ := mem_face_iff.mp hm
  rw [wt_neg,wt_axis] at hw
  rw [wt_mixed] at he'
  rwa [show m = idx 2 (2*q) by
    apply exp_ext <;> simp only [idx_left,idx_right] <;> omega] at hm

theorem original [IsAlgClosed K] (h : Branch P Q H z g 2 3 M D 4 1 D 3 k)
    (hd : D+1 = 4*q) (hk : k+1 = 3*q) :
    2 ≤ (border P).natDegree ∧ (border P).natDegree ≤ 2*q-2 ∧
      (coeffX P 1).natDegree ≤ 2*q-2 := by
  obtain ⟨t,ht,hp,_⟩ := h.minimal.common h.degrees (by decide : 0 < mixed 1 1 1)
  have hh := corner h hd hk
  have hv := hp.bound _ hh
  rw [wt_mixed,idx_left,idx_right] at hv
  obtain ⟨m,hm,hw⟩ := hp.realized
  have hu := h.leading_left.bound _ hm
  rw [wt_mixed] at hw hu
  have ha : t = q-1 := by omega
  have hi : idx 2 (2*q) ∈ (face (mixed 1 1) (↑(2:ℕ)*(t:ℤ)) P).support :=
    mem_face_iff.mpr ⟨hh,by rw [wt_mixed,idx_left,idx_right]; omega⟩
  have hb (i : ℕ) (hi' : i ≤ 1) : (coeffX P i).natDegree ≤ 2*q-2 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeffX_coeff]
    by_contra hn
    have hx := mem_support_iff.mpr hn
    have ht' := hp.bound _ hx
    rw [wt_mixed,idx_left,idx_right] at ht'
    exact h.minimal.keller.no_diagonal hp (by omega)
      ⟨_,hi,_,mem_face_iff.mpr ⟨hx,by rw [wt_mixed,idx_left,idx_right]; omega⟩,
        fun he => by have := congrArg (fun m => m 0) he; simp at this; omega⟩
  refine ⟨?_,by simpa using hb 0 (by decide),hb 1 le_rfl⟩
  obtain ⟨n,hn,hm⟩ := h.minimal.intercept h.degrees
  have hx := mem_support_iff.mp hm
  rw [← border_coeff] at hx
  exact le_trans (by omega) (Polynomial.le_natDegree_of_ne_zero hx)

end J2.TwoRoots
