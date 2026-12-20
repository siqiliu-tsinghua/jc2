module

public import J2.ThreeNinetyOne.Eleven.Quartic

/-! # The homogeneous part of degree twenty-six -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open MvPolynomial Residue Five357 TwoTen.Ten

variable {K : Type*} [Field K] [CharZero K]
    {P Q R A B : Plane K} {J β δ z : K} {r E : ℕ}

omit [CharZero K] in
theorem monomial_pull (δ r : K) :
    Pull 24 δ (monomial (idx 22 0) r) (C r*x K^22*quad δ^2) := by
  rw [Pull,invert,reindex_term,wt_idx,idx_right]
  norm_num [push,map_mul,map_pow,line_quad,show Five357.line K (C r) = C r from subst_C _ _ _,
    show Five357.line K (x K) = x K from subst_x _ _]
  ring

omit [CharZero K] in
theorem reduced_height (p : Box P 24 4 δ) :
    Bound (dir 1 0) (invert 1 48 (P-monomial (idx 22 0) (P.coeff (idx 22 0)))) 25 := by
  classical
  intro d hd
  obtain ⟨m,he,rfl⟩ := reindex_hit hd
  rw [mem_support_iff,coeff_sub,coeff_monomial] at he
  split at he
  · subst m
    simp at he
  rename_i hn
  rw [sub_zero] at he
  have hm : m ∈ P.support := mem_support_iff.mpr he
  have hi := p.inner _ hm
  have hy := p.degree _ hm
  rw [wt_dir] at hy
  rw [wt_inward] at hi
  rw [wt_dir,idx_left,idx_right,wt_dir]
  have hh : m 0 ≠ 22 ∨ m 1 ≠ 0 := by
    by_contra! hu
    have he' := idx_eta m
    rw [hu.1,hu.2] at he'
    exact hn he'
  norm_num at hi hy ⊢
  omega

theorem pull_high (h : Pull 24 δ P A) (p : Box P 24 4 δ) :
    Bound (dir 1 1) (move (δ/2) A-C (P.coeff (idx 22 0))*x K^22*
      (y K^2-C ((δ/2)^2)*x K^2)^2) 25 := by
  let r := P.coeff (idx 22 0)
  have hp : Pull 24 δ (P-monomial (idx 22 0) r) (A-C r*x K^22*quad δ^2) := by
    rw [Pull,map_sub,mul_sub,h,monomial_pull]
    simp only [invert,map_sub]
  have ht : Bound (dir 1 1) (A-C r*x K^22*quad δ^2) 25 :=
    (hp.transfer (a:=1) (b:=0) (by decide) (reduced_height p)).mono (by decide)
  have hw := moved ht (δ/2)
  rw [map_sub,map_mul,map_pow,move_quad,map_mul,map_pow] at hw
  simpa only [move,subst_C,subst_x] using hw

end J2.ThreeNinetyOne.Eleven
