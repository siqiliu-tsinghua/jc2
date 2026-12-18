module

public import J2.Five357.Normalize
public import J2.Fold.Reduction

/-! # Ten layers of the bracket, including the inhomogeneous terms -/

@[expose] public section
noncomputable section
namespace J2.Five357
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q : Plane K} {η u v ν J : K}

abbrev Board (K : Type*) := ℕ → Series K

/-- Channels 0 and 1 are the two polynomials. The last channel records the source. -/
def cell (r k m : ℕ) : Bool := decide (
  (r = 0 ∧ m+3*k ≤ 7 ∧ ¬(k = 0 ∧ m = 7) ∧ ¬(k = 2 ∧ m = 1)) ∨
  (r = 1 ∧ m+3*k ≤ 17 ∧ ¬(k = 0 ∧ (m = 3 ∨ m = 10))) ∨
  (r = 2 ∧ ((k = 7 ∧ m = 0) ∨ (k = 6 ∧ m = 4) ∨ (k = 5 ∧ m = 7) ∨
    (k = 5 ∧ m = 8) ∨ (k = 4 ∧ m = 10))))

def wtJac : Kernel ℤ := fun a b c d => (a:ℤ)*(17-d)-(7-b)*c

structure Rows (T : Board K) : Prop where
  sparse : ∀ r k m, m ≤ 10 → T r k m ≠ 0 → cell r k m
  jac : ∀ k m, m ≤ 10 → T 2 k m = Fold.row (T 0) (T 1) (coeffs wtJac) k m
  link : T 0 2 0*T 2 6 4 = 2*T 0 1 4*T 2 7 0
  square : T 2 6 4 ^ 2 = 4*T 2 7 0*T 2 5 8

structure Actual (T : Board K) : Prop extends Rows T where
  left : T 0 0 0 ≠ 0
  right : T 1 0 0 ≠ 0
  top : T 2 7 0 ≠ 0
  last : T 2 4 10 ≠ 0

def board (P Q : Plane K) : Board K
  | 0 => fun k m => entry P m k
  | 1 => fun k m => entry Q m k
  | 2 => fun k m => entry (-(y K*localJac 7 17 P Q)) m k
  | _ => fun _ _ => 0

theorem bracket (P Q : Plane K) (k m : ℕ) :
    board P Q 2 k m = Fold.row (board P Q 0) (board P Q 1) (coeffs wtJac) k m := by
  have he : -(y K*localJac 7 17 P Q) =
      (X 1*pderiv 1 P)*radial 17 Q - radial 7 P*(X 1*pderiv 1 Q) := by unfold localJac y; ring
  simp only [board]
  rw [he,entry_sub,entry_mul,entry_mul]
  simp only [Fold.row,Check.entry_radial,Check.entry_euler,idx_right,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold Fold.coeffs wtJac
  push_cast
  ring

private theorem expand (h : Raw P Q η u v ν J) :
    -(y K*localJac 7 17 P Q) = C J*(
      x K^0*y K^7 + C (2*η)*(x K^4*y K^6) +
      C (u+v)*(x K^7*y K^5) + C (η^2)*(x K^8*y K^5) + C (2*ν)*(x K^10*y K^4) +
      x K^11*(C (η*(u+v))*y K^4+C (u*v+2*η*ν)*(x K^3*y K^3) +
        C (ν*(u+v))*(x K^6*y K^2) + C (ν^2)*(x K^9*y K))) := by
  rw [h.equation]
  simp only [factor,map_add,map_mul,map_neg,map_pow,map_ofNat]
  ring

theorem Raw.source (h : Raw P Q η u v ν J) (k m : ℕ) (hm : m ≤ 10) :
    board P Q 2 k m = J*((if 0 = m ∧ 7 = k then (1:K) else 0) +
      (if 4 = m ∧ 6 = k then 2*η else 0) + (if 7 = m ∧ 5 = k then u+v else 0) +
      (if 8 = m ∧ 5 = k then η^2 else 0) + (if 10 = m ∧ 4 = k then 2*ν else 0)) := by
  simp only [board,expand h]
  rw [entry_scale]
  simp only [entry_add,entry_monomial,entry_xy,entry_x_pow_mul (by omega : m < 11),add_zero]

theorem Trim.actual [CharZero K] (h : Trim P Q η u v ν J) : Actual (board P Q) := by
  have top : board P Q 2 7 0 = J := by simp [h.source 7 0 (by decide)]
  have ht : board P Q 2 6 4 = J*(2*η) := by simp [h.source 6 4 (by decide)]
  refine ⟨⟨?_,fun k m _ => bracket _ _ _ _,?_,?_⟩,h.left,h.right,top.trans_ne h.nz,?_⟩
  · intro r k m hm hn
    unfold cell
    rw [decide_eq_true_eq]
    match r with
    | 0 =>
      have he := h.first _ (mem_support_iff.mpr (show entry P m k ≠ 0 from hn))
      rw [wt_dir,idx_left,idx_right] at he
      refine Or.inl ⟨rfl,by omega,?_,?_⟩
      · rintro ⟨rfl,rfl⟩; exact hn h.plain
      · rintro ⟨rfl,rfl⟩; exact hn h.low
    | 1 =>
      have he := h.second _ (mem_support_iff.mpr (show entry Q m k ≠ 0 from hn))
      rw [wt_dir,idx_left,idx_right] at he
      refine Or.inr (Or.inl ⟨rfl,by omega,?_⟩)
      rintro ⟨rfl,rfl|rfl⟩
      · exact hn h.square
      · exact hn h.linear
    | 2 =>
      refine Or.inr (Or.inr ⟨rfl,?_⟩)
      by_contra he
      apply hn
      rw [h.source k m hm]
      simp only [ite_eq_right (by omega : ¬(0 = m ∧ 7 = k)),ite_eq_right (by omega : ¬(4 = m ∧ 6 = k)),
        ite_eq_right (by omega : ¬(7 = m ∧ 5 = k)),ite_eq_right (by omega : ¬(8 = m ∧ 5 = k)),
        ite_eq_right (by omega : ¬(10 = m ∧ 4 = k)),add_zero,mul_zero]
    | _+3 => exact False.elim (hn rfl)
  · rw [ht,top]
    simp only [board,h.link]
    ring
  · rw [ht,top,h.source 5 8 (by decide)]
    norm_num
    ring
  · rw [h.source 4 10 le_rfl]
    simpa using mul_ne_zero h.nz (mul_ne_zero (two_ne_zero (α := K)) h.unit)

end J2.Five357
