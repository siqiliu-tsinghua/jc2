module

public import J2.TwoTwenty.Rows

/-! # Endpoint bounds and the exceptional bottom coefficient of the third power -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial TwoTen.Ten

variable {K : Type*} [Field K] {P Q : Plane K} {r s i j : ℕ} {δ J : K}

theorem layer_entry (hj : j ≤ r*5) (P : Plane K) (i : ℕ) :
    (layer r P i).coeff j = entry P i (r*5-j) := by
  rw [layer,coeff_reflect,revAt_le hj,coeffX_coeff]

theorem Sheet.total (h : Sheet r 1 δ P) :
    Bound (inward 2 2) P (-↑r) := by
  have hb : Bound (inward 2 2) (move (-δ) P) (-↑r) := by
    intro t ht
    have hh := h.low t ht
    rw [wt_inward] at hh ⊢
    omega
  have he := hb.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) δ)
  rw [move,subst_subst,subst_x,shiftY,shiftY,map_add,map_mul,map_pow,subst_C,subst_x,subst_y,
    map_neg,neg_mul,add_assoc,add_neg_cancel,add_zero,subst_id] at he
  exact he

theorem Sheet.degree (h : Sheet r 1 δ P) (i : ℕ) :
    (layer r P i).natDegree ≤ r*9/2+i := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases hl : j ≤ r*5
  · rw [layer_entry hl]
    by_contra hn
    have hh := h.total _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at hh
    omega
  rw [layer,coeff_reflect,revAt_eq_self_of_lt (by omega)]
  exact coeff_eq_zero_of_natDegree_lt ((h.height.horizontal_degree i).trans_lt (by omega))

theorem Sheet.first (h : Sheet r 1 δ P) : (layer r P 1).coeff 0 = r := by
  rw [layer_entry (by omega),Nat.sub_zero,← slice_coeff,h.top]
  simpa using coeff_X_add_C_pow (1:K) r 1

theorem Sheet.low_second [CharZero K] (h : Sheet 3 1 δ P) :
    (layer 3 P 2).coeff 15 = δ*(layer 3 P 1).coeff 14-δ^2*(head 3 P).coeff 13 := by
  have hz : entry (move (-δ) P) 2 0 = 0 := by
    by_contra hn
    have ht := h.low _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at ht
    omega
  have ht := translateY_second (u := C (-δ)*X) (by simp) P
  have hm : translateY (C (-δ)*X) P = move (-δ) P := by simp [translateY,move,shiftY]
  rw [hm] at ht
  have he := congrArg (fun f : Polynomial K => f.coeff 0) ht
  unfold entry at hz
  rw [layer_entry (by decide),layer_entry (by decide),head_entry (by decide)]
  norm_num [coeff_derivative,coeffX_coeff,border_coeff,entry,hz,← map_pow] at he ⊢
  linear_combination -he/2

/-- All remaining arguments take place in the single polynomial variable q. -/
structure LocalFrame (r s : ℕ) (δ J : K) (f g F G H I : Polynomial K) : Prop extends
    Rows r s δ J f g F G H I where
  types : r = 3 ∧ s = 4 ∨ r = 2 ∧ s = 5
  lead : F.coeff 0 = r
  dF : F.natDegree ≤ r*9/2+1
  dG : G.natDegree ≤ s*9/2+1
  dH : H.natDegree ≤ r*9/2+2
  dI : I.natDegree ≤ s*9/2+2
  low : r = 3 → H.coeff 15 = δ*F.coeff 14-δ^2*f.coeff 13
  small : r = 2 → H.natDegree ≤ 10

/-- Only the single-corner argument uses the arc constraints in Physical. -/
structure Frame (r s : ℕ) (δ J : K) (f g F G H I b : Polynomial K) : Prop extends
    LocalFrame r s δ J f g F G H I where
  physical : Physical r δ f F H b

theorem Form.frame [CharZero K] [IsAlgClosed K] (h : Form r s P Q δ J)
    (hrs : r+s = 7) (hr : r = 2 ∨ r = 3) :
    ∃ b, Frame r s δ J (head r P) (head s Q)
      (layer r P 1) (layer s Q 1) (layer r P 2) (layer s Q 2) b := by
  obtain ⟨b,hb⟩ := h.physical hrs hr
  refine ⟨b,⟨h.rows hrs hr,by omega,h.left.first,h.left.degree _,h.right.degree _,
    h.left.degree _,h.right.degree _,?_,?_⟩,hb⟩
  · rintro rfl
    exact h.left.low_second
  · rintro rfl
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [layer,coeff_reflect,revAt_eq_self_of_lt (by omega)]
    exact coeff_eq_zero_of_natDegree_lt ((h.left.height.horizontal_degree 2).trans_lt (by omega))

theorem from_branch [CharZero K] [IsAlgClosed K] {H : Plane K} {z : K}
    (h : Branch P Q H z 55 r s 45 10 5 1 5 4 9) (hrs : r+s = 7) :
    ∃ (δ J : K) (f g F G H I b : Polynomial K), Frame r s δ J f g F G H I b := by
  obtain ⟨_,_,_,_,_,hz,g⟩ := input h
  obtain ⟨U,V,δ,J,t⟩ := form g hz hrs
  obtain ⟨b,hh⟩ := t.frame hrs (by have := g.left; have := g.right; omega)
  exact ⟨_,_,_,_,_,_,_,_,_,hh⟩

end J2.TwoTwenty
