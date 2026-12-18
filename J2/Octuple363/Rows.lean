module

public import J2.Octuple363.Index
public import J2.Fold.Reduction

/-! # Angular products and the localized Jacobian -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open scoped Classical

open MvPolynomial Check
open Fold (Series Kernel jacWeight)

variable {K : Type*} [Field K] {P Q : Plane K} {u v i j k m a d r s n N : ℕ}

theorem At.left (h : At r k m n N) : (n:K) = 4*(k:K)-m := by
  have he : (n:K)+m = 4*k := by simpa using congrArg (Nat.cast : ℕ → K) h.1
  exact eq_sub_of_add_eq he

theorem At.right (h : At r k m n N) : (N:K) = r+3*(m:K)-11*k := by
  have he : (N:K)+11*k = r+3*(m:K) := by simpa using congrArg (Nat.cast : ℕ → K) h.2
  exact eq_sub_of_add_eq he

theorem At.jac (hp : Lower (8*r) P) (hq : Lower (8*s) Q) {i j : ℕ}
    (ht : At (8*r+8*s) k m i j) :
    Fold.row (read (8*r) P) (read (8*s) Q) (Fold.coeffs (jacWeight r s)) k m =
      entry (y K*localJac (3*r) (3*s) P Q) i j := by
  let W : Kernel K := fun a b c d => (3*(r:K)-a)*d-b*(3*(s:K)-c)
  rw [row_eq hp hq ht _ W]
  · have he : y K*localJac (3*r) (3*s) P Q = radial (3*r) P*(X 1*pderiv 1 Q) -
        (X 1*pderiv 1 P)*radial (3*s) Q := by unfold localJac y; ring
    rw [he,entry_sub,entry_mul,entry_mul]
    simp only [Fold.row,W,entry_euler,entry_radial,idx_right,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    push_cast
    ring
  intro a b c d x y z t h h'
  unfold W Fold.coeffs jacWeight
  rw [h.left,h.right,h'.left,h'.right]
  push_cast
  ring

theorem read_scale (P : Plane K) (z : K) :
    read u (C z*P) k m = z*read u P k m := by
  unfold read
  split <;> simp [entry_scale]

theorem read_product (hp : Lower u P) (hq : Lower v Q) :
    read (u+v) (P*Q) k m = Fold.row (read u P) (read v Q) (Fold.coeffs (fun _ _ _ _ => 1)) k m := by
  by_cases ht : At (u+v) k m (4*k-m) (u+v+3*m-11*k)
  · rw [ht.read_eq,row_eq hp hq ht _ (fun _ _ _ _ => 1)
      (by intros; simp [Fold.coeffs]),entry_mul]
    simp [Fold.row]
  rw [read,ite_eq_right (by unfold At at ht; omega)]
  exact (not_ne_iff.mp (mt row_supported ht)).symm

theorem read_jac (hp : Lower (8*r) P) (hq : Lower (8*s) Q) :
    Fold.row (read (8*r) P) (read (8*s) Q) (Fold.coeffs (jacWeight r s)) k m =
      read (8*r+8*s) (y K*localJac (3*r) (3*s) P Q) k m := by
  by_cases ht : At (8*r+8*s) k m (4*k-m) (8*r+8*s+3*m-11*k)
  · rw [ht.read_eq,ht.jac hp hq]
  rw [read,ite_eq_right (by unfold At at ht; omega)]
  exact not_ne_iff.mp (mt row_supported ht)

theorem read_atom (ht : At u a d i j) (z : K) :
    read u (C z*(x K^i*y K^j)) k m = if k = a ∧ m = d then z else 0 := by
  by_cases he : k = a ∧ m = d
  · obtain ⟨rfl,rfl⟩ := he
    rw [ht.read_eq,entry_monomial,ite_eq_left (by simp),ite_eq_left (by simp)]
  rw [ite_eq_right he,read]
  split
  · rw [entry_monomial,ite_eq_right]
    unfold At at ht
    omega
  rfl

end J2.Octuple363
