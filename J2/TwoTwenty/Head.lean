module

public import J2.TwoTwenty.Form
public import J2.GD.Reflection
public import J2.Good.Specialize

/-! # Reversed leading coefficients and the two pure ninth-order corners -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial Residue TwoTen.Ten

variable {K : Type*} [Field K] {P Q : Plane K} {r s : ℕ} {δ J : K}

def head (r : ℕ) (P : Plane K) := (border P).reflect (r*5)

theorem head_entry {i : ℕ} (h : i ≤ r*5) (P : Plane K) :
    (head r P).coeff i = entry P 0 (r*5-i) := by
  rw [head,coeff_reflect,revAt_le h,border_coeff,entry]

theorem Sheet.side (h : Sheet r 1 δ P) : (border P).natDegree ≤ r*5 := by
  rw [← coeffX_zero]
  exact h.height.horizontal_degree _

theorem Sheet.zero (h : Sheet r 1 δ P) {j : ℕ} (hj : 2*j < r) :
    entry P 0 j = 0 := by
  rw [entry,← border_coeff,← border_shear P (show 0 < 1 by decide) (-δ),border_coeff]
  by_contra hn
  have ht := h.low _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at ht
  omega

theorem Sheet.head_bound (h : Sheet r 1 δ P) : (head r P).natDegree ≤ r*9/2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases le_or_gt i (r*5) with he|he
  · rw [head_entry he]
    exact h.zero (by omega)
  rw [head,coeff_reflect,revAt_eq_self_of_lt he]
  exact coeff_eq_zero_of_natDegree_lt (h.side.trans_lt he)

theorem Sheet.leading (h : Sheet r 1 δ P) : (head r P).coeff 0 = 1 := by
  rw [head_entry (by omega),Nat.sub_zero,← slice_coeff,h.top,coeff_zero_eq_eval_zero]
  simp

theorem Form.theta (h : Form r s P Q δ J) (hrs : r+s = 7) :
    GD.theta s r (head r P) (head s Q) = C J*X^31 := by
  have hj := congrArg border h.equation
  rw [border_localJac] at hj
  simp at hj
  have ht : GD.theta s r (border P) (border Q) = -(C J*X^4) := by
    rw [GD.theta_eq]
    linear_combination -X * hj
  have hh := GD.reflect_theta h.left.side h.right.side (m := s) (n := r) (by ring)
  rw [ht,← add_mul,hrs,reflect_neg,reflect_C_mul_X_pow,neg_inj] at hh
  exact hh.symm

structure Pure (r s : ℕ) (f g : Polynomial K) (J : K) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  df : f.natDegree = r*9/2
  dg : g.natDegree = s*9/2
  jn : J ≠ 0
  eqn : GD.theta s r f g = C J*X^31

theorem Form.pure (h : Form r s P Q δ J) (hrs : r+s = 7) :
    Pure r s (head r P) (head s Q) J := by
  have hf := h.left.head_bound
  have hg := h.right.head_bound
  have ht := GD.theta_le s r (head r P) (head s Q)
  rw [h.theta hrs,natDegree_C_mul h.jn,natDegree_X_pow] at ht
  exact ⟨h.left.leading,h.right.leading,by omega,by omega,h.jn,h.theta hrs⟩

variable {f g : Polynomial K}

theorem Pure.product (h : Pure 3 4 f g J) : J = -2*f.coeff 13*g.coeff 18 := by
  have ht := GD.theta_top 4 3 f g
  rw [h.eqn,← coeff_natDegree,← coeff_natDegree,h.df,h.dg,coeff_C_mul_X_pow] at ht
  norm_num at ht
  linear_combination ht

theorem Pure.segment (h : Pure r s f g J) : Good.Segment s r 31 f g :=
  ⟨h.f0,h.g0,by rw [h.eqn]; exact dvd_mul_left _ _⟩

end J2.TwoTwenty
