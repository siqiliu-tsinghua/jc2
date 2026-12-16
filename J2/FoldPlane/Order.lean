module

public import J2.FoldPlane.Bracket

/-! # Row congruences and additivity of order for the folded bracket -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {H : Polynomial K} {A B D E M N : Plane K}

/-- Congruence through the first n rows of the folded table. -/
def Agree (n : ℕ) (P Q : Plane K) := x K^n ∣ P-Q

namespace Agree

@[refl] theorem refl (P : Plane K) : Agree n P P := by simp [Agree]

theorem of_eq (h : P = Q) : Agree n P Q := h ▸ refl P

@[symm] theorem symm (h : Agree n P Q) : Agree n Q P := by
  unfold Agree at *
  rwa [← neg_sub,dvd_neg]

theorem trans (h : Agree n P Q) (g : Agree n Q R) : Agree n P R :=
  by rw [Agree,← sub_add_sub_cancel P Q R]; exact dvd_add h g

theorem weaken (h : Agree n P Q) (hi : i ≤ n) : Agree i P Q := (pow_dvd_pow _ hi).trans h

theorem add (h : Agree n P Q) (g : Agree n U V) : Agree n (P+U) (Q+V) := by
  rw [Agree,add_sub_add_comm]
  exact dvd_add h g

theorem sub (h : Agree n P Q) (g : Agree n U V) : Agree n (P-U) (Q-V) := by
  rw [Agree,sub_sub_sub_comm]
  exact dvd_sub h g

theorem mul (h : Agree n P Q) (g : Agree n U V) : Agree n (P*U) (Q*V) := by
  rw [Agree,show P*U-Q*V = (P-Q)*U+Q*(U-V) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right g _)

theorem pow (h : Agree n P Q) (i : ℕ) : Agree n (P^i) (Q^i) := by
  induction i with
  | zero => simp [refl]
  | succ i ih => rw [pow_succ,pow_succ Q]; exact ih.mul h

theorem raise (h : Agree n P Q) (g : x K^m ∣ R) : Agree (m+n) (R*P) (R*Q) := by
  rw [Agree,← mul_sub,pow_add]
  exact mul_dvd_mul g h

theorem cancel_left (h : Agree n (R*P) (R*Q)) (hr : border R ≠ 0) : Agree n P Q := by
  apply x_pow_cancel hr
  rw [mul_sub]
  exact h

theorem cross (r s : ℕ) (h : Agree n P Q) (g : Agree n U V) :
    Agree n (FoldPlane.cross r s P U) (FoldPlane.cross r s Q V) := by
  rw [Agree,← sub_add_sub_cancel _ (FoldPlane.cross r s P V) _,← cross_sub,
    cross_swap r s P V,cross_swap r s Q V,neg_sub_neg,← cross_sub]
  exact dvd_add (cross_dvd r s P g) (cross_dvd s r V h.symm)

theorem entry_eq (h : Agree n P Q) (hi : i < n) (j : ℕ) : entry P i j = entry Q i j := by
  have he := x_dvd_entry (show x K^n ∣ P-Q from h) hi j
  rwa [entry_sub,sub_eq_zero] at he

end Agree

theorem diag_dvd (K : Type*) [Field K] (n : ℕ) : x K^n ∣ diag K n := dvd_mul_right _ _

end J2.FoldPlane
