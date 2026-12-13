module

public import J2.Local.Offset
public import J2.Local.Column

/-! # Removing an external factor at an integer slope -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q W : Plane K} {a b R S : ℤ} {n : ℕ}

theorem wt_unpad {m : Exponent} (hm : wt (inward a 1) m ≤ R) (b : ℤ) :
    wt (dir 1 b) (idx (R-wt (inward a 1) m).toNat (m 1)) = R+wt (dir 1 (a+b)) m := by
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr hm),wt_inward,wt_dir]
  ring

theorem Bound.unpad (hp : Bound (inward a 1) P R) (hq : Bound (dir 1 (a+b)) P S) :
    Bound (dir 1 b) (reindex (inward a 1) R 1 P) (R+S) := by
  intro m hm
  obtain ⟨d,hd,rfl⟩ := reindex_hit hm
  rw [wt_unpad (hp d hd)]
  exact add_le_add_right (hq d hd) R

theorem face_monomial (w : Weight) (R : ℤ) (m : Exponent) (c : K) :
    face w R (monomial m c) = if wt w m = R then monomial m c else 0 := by
  ext d
  by_cases hd : d = m
  · subst d; rw [coeff_face]; split <;> simp
  · rw [coeff_face]; split <;> split <;> simp [coeff_monomial,Ne.symm hd]

theorem Bound.face_unpad (hp : Bound (inward a 1) P R) (b S : ℤ) :
    face (dir 1 b) (R+S) (reindex (inward a 1) R 1 P) =
      reindex (inward a 1) R 1 (face (dir 1 (a+b)) S P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [reindex_monomial]
  have hh := wt_unpad (hp m hm) b
  simp only [face_monomial,hh,add_right_inj]
  split <;> simp [reindex_monomial]

theorem reindex_xy (w : Weight) (R : ℤ) (i j : ℕ) (c : K) :
    reindex w R 1 (C c*(x K^i*y K^j)) =
      C c*(x K^(R-(i*w 0+j*w 1)).toNat*y K^j) := by
  have he := monomial_pair (idx i j) c
  rw [idx_left,idx_right] at he
  rw [← he,reindex_term,wt_pair,idx_left,idx_right]

theorem reindex_unscaled (n : ℕ) (P : Plane K) :
    reindex (inward n 1) 0 1 P = subst (x K) (x K^n*y K) P := by
  rw [P.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [reindex_term,monomial_pair,map_mul,map_mul,map_pow,map_pow,subst_x,subst_y,subst_C,
    wt_inward,one_mul,zero_sub,neg_neg,← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast,
    pow_add,pow_mul,mul_pow]
  ring

theorem reindex_source (W : Plane K) (J : K) :
    reindex (inward 4 1) (-24) 1 (C J*(x K^25*(y K+W))) =
    x K*(C J*(x K^4*y K+subst (x K) (x K^4*y K) W)) := by
  have hx : Bound (inward 4 1) (x K^25) (-24) :=
    ((bound_x K _).pow 25).mono (by decide)
  have hv : Bound (inward 4 1) (y K+W) 0 := by
    intro d _; rw [wt_inward,one_mul]; omega
  have hh : reindex (inward 4 1) (-24) 1 (x K^25) = x K := by
    simpa using reindex_xy (inward 4 1) (-24) 25 0 (1:K)
  rw [reindex_C_mul,show (-24:ℤ) = -24+0 by decide,hx.reindex_mul hv,hh,
    show reindex (inward 4 1) 0 1 (y K+W) = _ from reindex_unscaled 4 (y K+W),map_add,subst_y]
  ring

theorem jac_unpad [CharZero K] (hp : Bound (inward 4 1) P (-12))
    (hq : Bound (inward 4 1) Q (-16)) (ho : Offset W n) {J : K}
    (he : localJac 12 16 P Q = C J * (x K^25 * (y K+W))) :
    jac (reindex (inward 4 1) (-16) 1 Q) (reindex (inward 4 1) (-12) 1 P) =
      C J*(x K^4*y K+W) := by
  have ht := reindex_inward hp hq 12 16
  norm_num only [one_mul,Int.cast_one,he] at ht
  rw [reindex_source,subst_of_pderiv_one_zero ho.partial] at ht
  apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  rw [← ht,jac,localJac,radial,radial,Int.cast_zero]
  ring

end J2
