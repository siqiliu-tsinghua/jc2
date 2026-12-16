module

public import J2.SevenNine.Lift

/-! # Even and odd parts have weights at most 2n and 2n minus thirteen -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open MvPolynomial Residue Light

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

theorem even_slice (P : Plane K) (n : ℕ) :
    slice (dup P) (2*n) = slice P n ∧ slice (dup P) (2*n+1) = 0 := by
  have hs {ι : Type} (s : Finset ι) (f : ι → Plane K) (j : ℕ) :
      slice (∑ t ∈ s, f t) j = ∑ t ∈ s, slice (f t) j := by simp [slice,stripe]
  rw [P.as_sum,map_sum,hs,hs,hs]
  constructor
  · apply Finset.sum_congr rfl
    intro d _
    rw [monomial_pair,dup,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
      ← pow_mul,slice_scale,slice_scale,slice_xy,slice_xy]
    simp
  apply Finset.sum_eq_zero
  intro d _
  rw [monomial_pair,dup,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    ← pow_mul,slice_scale,slice_xy,ite_eq_right (by omega),mul_zero]

theorem pair_even (A B : Plane K) (n : ℕ) : slice (pair A B) (2*n) = slice A n := by
  rw [pair,slice_add,(even_slice A n).1]
  cases n with
  | zero =>
    have h₀ : slice (y K) 0 = 0 := by simpa using slice_y_pow (K := K) 1 0
    simp [slice_mul,h₀]
  | succ n => rw [show 2*(n+1) = 2*n+1+1 by omega,slice_y_mul,(even_slice B n).2,add_zero]

theorem pair_odd (A B : Plane K) (n : ℕ) : slice (pair A B) (2*n+1) = slice B n := by
  rw [pair,slice_add,(even_slice A n).2,slice_y_mul,zero_add,(even_slice B n).1]

theorem pair_injective (h : pair A B = pair U V) : A = U ∧ B = V :=
  ⟨slice_ext (fun j => by rw [← pair_even A B,h,pair_even]),
    slice_ext (fun j => by rw [← pair_odd A B,h,pair_odd])⟩

theorem pair_bounds (h : Bound (dir 4 13) (pair A B) (26*n)) :
    Bound (dir 4 26) A (26*n) ∧ Bound (dir 4 26) B (26*n-13) := by
  constructor
  · intro d hd
    have he : entry (pair A B) (d 0) (2*d 1) ≠ 0 := by
      rw [← slice_coeff,pair_even,slice_coeff,entry,idx_eta]
      exact mem_support_iff.mp hd
    have ht := h _ (mem_support_iff.mpr he)
    rw [wt_dir,idx_left,idx_right] at ht
    rw [wt_dir]; omega
  intro d hd
  have he : entry (pair A B) (d 0) (2*d 1+1) ≠ 0 := by
    rw [← slice_coeff,pair_odd,slice_coeff,entry,idx_eta]
    exact mem_support_iff.mp hd
  have ht := h _ (mem_support_iff.mpr he)
  rw [wt_dir,idx_left,idx_right] at ht
  rw [wt_dir]; omega

theorem rise_bound {e : ℤ} (h : Bound (dir 4 26) A (26*n-e)) (hd : u.natDegree ≤ 5)
    (he : rise u A = x K^(6*n)*P) : Bound (dir 4 2) P (2*n-e) := by
  have hv : Bound (dir 4 2) (arg u) 26 := by
    refine ((((bound_x K _).pow 6).mul (bound_y K _)).mono (by decide)).sub ?_
    intro d ht
    have ha := along_degree hd 2 d ht
    have hb := along_bound u d ht
    rw [wt_dir] at ha ⊢
    rw [wt_axis] at hb
    omega
  have hh : Bound (dir 4 2) (rise u A) (26*n-e) := h.subst (bound_x _ _) hv
  rw [he] at hh
  intro d hd'
  have hn : entry (x K^(6*n)*P) (d 0+6*n) (d 1) ≠ 0 := by
    rw [entry_pad,entry,idx_eta]
    exact mem_support_iff.mp hd'
  have ht := hh _ (mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at ht
  rw [wt_dir]; omega

theorem rise_top (h : MonicY (pair A B) (2*n)) (he : rise u A = x K^(6*n)*P) :
    slice P n = 1 := by
  have hb : Bound (axis 1) A n := by
    apply horizontal_bound
    intro j hj
    rw [← pair_even A B,h.bound.slice_zero (by omega)]
  have hm : rise u A = scaleY (Polynomial.X^6) (Twisted.moveBy u A) := by
    simp [rise,scaleY,Twisted.moveBy,moveY,subst_subst,subst_along,arg]
  have ht := congrArg (fun F => slice F n) he
  rw [hm] at ht
  change slice (scaleY _ _) _ = slice _ n at ht
  rw [slice_scaleY,Twisted.moveBy,hb.slice_moveY,← pair_even A B,h.top,mul_one,
    ← pow_mul,slice_x_pow_mul] at ht
  exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) (by rw [← ht,mul_one])

end J2.SevenNine
