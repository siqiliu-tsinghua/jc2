module

public import J2.Fourteen360.Line
public import J2.Fourteen360.Coefficients

/-! # Corner and support of the eight-layer system -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Fold MvPolynomial

variable {K : Type*} [Field K] {F G : Series K} {P Q : Plane K}
    {L b e J : K} {k m i j : ℕ}

theorem width (h : ∀ k m, m ≤ 8 → F k m ≠ 0 → admissible 0 k m)
    (i : ℕ) (hi : 4 < i) : F i 0 = 0 := by
  by_contra hn
  have he := of_decide_eq_true (h i 0 (by decide) hn)
  omega

theorem height (h : ∀ k m, m ≤ 8 → G k m ≠ 0 → admissible 1 k m)
    (i : ℕ) (hi : 7 < i) : G i 0 = 0 := by
  by_contra hn
  have he := of_decide_eq_true (h i 0 (by decide) hn)
  omega

private theorem corner (hf : ∀ k m, m ≤ 8 → F k m ≠ 0 → admissible 0 k m)
    (hg : ∀ k m, m ≤ 8 → G k m ≠ 0 → admissible 1 k m) (L : K) :
    leftSide F G L 11 0 = lead F G := by
  rw [leftSide,delay,mul_zero,add_zero,Fold.row,Finset.sum_eq_single 4]
  · norm_num [Fold.coeffs,kernel,lead]
  · intro i _ hi
    rcases le_or_gt i 4 with hj|hj
    · simp [height hg (11-i) (by omega)]
    · simp [width hf i hj]
  simp

private theorem support {n : ℕ} (h : Terminal n P) (hn : rev (2*n) P k m ≠ 0) :
    k ≤ 2*n ∧ m ≤ 6*k ∧ 5*k ≤ 7*n+m := by
  unfold rev at hn
  split at hn
  · have h₁ := h.upper _ (mem_support_iff.mpr hn)
    have h₂ := h.lower _ (mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at h₁
    rw [wt_inward,idx_left,idx_right] at h₂
    omega
  contradiction

theorem Raw.actual (h : Raw P Q b e J) : Actual (rev 6 P) (rev 10 Q) b⁻¹ := by
  have hf : ∀ k m, m ≤ 8 → rev 6 P k m ≠ 0 → admissible 0 k m := by
    intro k m _ hn
    exact decide_eq_true (Or.inl ⟨rfl,support h.first hn⟩)
  have hg : ∀ k m, m ≤ 8 → rev 10 Q k m ≠ 0 → admissible 1 k m := by
    intro k m _ hn
    have hh := support h.second hn
    refine decide_eq_true (Or.inr ⟨rfl,hh.1,hh.2.1,hh.2.2,?_⟩)
    rintro ⟨rfl,rfl⟩
    exact hn h.free
  have he := h.line (by decide : 11 ≤ 15) (by decide : 0 ≤ 8)
  rw [corner hf hg] at he
  have ht : lead (rev 6 P) (rev 10 Q) = -J*b^5 := by simpa using he
  refine ⟨⟨hf,hg,fun k m hk hm => ?_,fun _ hi _ => h.quadratic hi,fun _ hi _ => h.cubic hi⟩,
    h.first.nz,h.second.nz,?_,inv_ne_zero h.unit⟩
  · rw [h.line hk hm,rightSide,ht]
  intro hz
  have hv : -J*b^5 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h.jn) (pow_ne_zero _ h.unit)
  exact hv (by rw [← ht,lead,hz,mul_zero,zero_mul])

end J2.Fourteen360
