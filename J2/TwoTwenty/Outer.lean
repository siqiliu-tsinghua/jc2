module

public import J2.TwoTwenty.Head
public import J2.Light.Pair
public import J2.Light.Turn

/-! # The light end of the finite table and its polynomial source -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open MvPolynomial TwoTen.Ten

variable {K : Type*} [Field K] {P Q : Plane K} {r s E F : ℕ} {δ J : K}

def outer (r : ℕ) (P : Plane K) := cross (↑(r*5:ℕ)) (back r P)

theorem recover_source (h : Form r s P Q δ J) (hrs : r+s = 7) :
    jac (back r P) (back s Q) = C J*x K^3*(C δ+x K*y K)^3 := by
  have he : axis 0 = inward 0 (-1) := by funext i; fin_cases i <;> norm_num [axis]
  have hp := h.left.width
  have hq := h.right.width
  rw [back,back,he]
  rw [he] at hp hq
  have ht := reindex_inward hp hq r s
  have h₃ : C (3:K) = (3:Plane K) := map_ofNat C _
  have hx : ((-1:ℤ):Plane K)*localJac r s P Q =
      C (-J)*(x K^0*y K^3) + C (-3*J*δ)*(x K^1*y K^2) +
        C (-3*J*δ^2)*(x K^2*y K^1) + C (-J*δ^3)*(x K^3*y K^0) := by
    rw [h.equation]
    simp [h₃]
    ring
  rw [hx,map_add,map_add,map_add,reindex_xy,reindex_xy,reindex_xy,reindex_xy,
    ← Nat.cast_add,hrs] at ht
  norm_num at ht
  rw [local_zero,h₃] at ht
  apply mul_left_cancel₀ (neg_ne_zero.mpr (X_ne_zero (0:Fin 2) : x K ≠ 0))
  linear_combination ht

def weight (J δ : K) : Plane K :=
  C (-J)*y K^3*(y K+C δ*x K)^3

theorem cross_source (hp : Bound (axis 1) P E) (hq : Bound (axis 1) Q F) (hs : E+F = 35)
    (hj : jac P Q = C J*x K^3*(C δ+x K*y K)^3) :
    localJac E F (cross E P) (cross F Q) = x K^31*weight J δ := by
  have he : axis 1 = mixed 1 0 := by funext i; fin_cases i <;> norm_num [axis]
  rw [he] at hp hq
  have ht := reindex_mixed hp hq
  have h₃ : C (3:K) = (3:Plane K) := map_ofNat C _
  have hu : -((1:ℤ):Plane K)*y K*jac P Q =
      monomial (idx 6 4) (-J)+monomial (idx 5 3) (-3*J*δ)+
      monomial (idx 4 2) (-3*J*δ^2)+monomial (idx 3 1) (-J*δ^3) := by
    rw [hj]
    simp [monomial_pair,h₃]
    ring
  rw [hu,map_add,map_add,map_add,reindex_term,reindex_term,reindex_term,reindex_term,
    ← Nat.cast_add,hs] at ht
  norm_num [wt_mixed] at ht
  rw [cross,cross,he,ht,h₃,weight,map_neg]
  ring

theorem Form.outer_source (h : Form r s P Q δ J) (hrs : r+s = 7) :
    localJac ↑(r*5:ℕ) ↑(s*5:ℕ) (outer r P) (outer s Q) = x K^31*weight J δ :=
  cross_source (reindex_y _ h.left.height) (reindex_y _ h.right.height)
    (by omega) (recover_source h hrs)

theorem outer_bounds (r : ℕ) (P : Plane K) : Moment.Box (outer r P) (r*5) r :=
  Moment.turn_bound ..

theorem Sheet.outer_row (h : Sheet r 1 δ P) {i : ℕ} (hi : i ≤ r) :
    slice (outer r P) (r-i) = Polynomial.reflect (r*5) (coeffX P i) := by
  have hh : Bound (axis 1) (back r P) (↑(r*5:ℕ)) := reindex_y _ h.height
  rw [outer,cross,hh.cross_slice]
  congr 1
  ext j
  rw [coeffX_coeff,coeffX_coeff,back_entry h.width hi]

theorem Sheet.outer_border (h : Sheet r 1 δ P) :
    border (outer r P) = (Polynomial.X+1)^r := by
  have hbox : Moment.Box P r (r*5) := ⟨h.width,h.height⟩
  have hd : (slice P (r*5)).natDegree = r := by
    rw [h.top,Polynomial.natDegree_pow,Polynomial.natDegree_X_add_C,mul_one]
  change border (Moment.turn r (r*5) P) = _
  rw [hbox.border_reverse hd,h.top,reverse_pow,Polynomial.reverse_add_C,Polynomial.natDegree_X,
    pow_one,map_one,one_mul]
  have hx : (Polynomial.X : Polynomial K).reverse = 1 := by
    simpa using Polynomial.reverse_mul_X_pow (Polynomial.C (1 : K)) 1 |>.trans
      (Polynomial.reverse_C _)
  rw [hx,add_comm]

theorem Form.arc [CharZero K] [IsAlgClosed K] (h : Form r s P Q δ J)
    (hrs : r+s = 7) (hr : r = 2 ∨ r = 3) :
    ∃ p : Polynomial K, p.eval 0 = -1 ∧
      Light.Deep 5 (r*5) (subst (x K) (y K+along p) (outer r P)) ∧
      Light.Deep 5 (s*5) (subst (x K) (y K+along p) (outer s Q)) := by
  have he := h.outer_source hrs
  rw [show 31 = r*5+s*5-4 by omega] at he
  have ht : Starts (Residue.center (-1) (outer r P)) r := by
    have hb : border (Residue.center (-1) (outer r P)) = Polynomial.X^r := by
      rw [Residue.border_center,h.left.outer_border,Polynomial.pow_comp,Polynomial.add_comp,
        Polynomial.X_comp,Polynomial.one_comp,map_neg,map_one,add_assoc,neg_add_cancel,add_zero]
    constructor <;> rw [hb]
    · exact pow_ne_zero _ Polynomial.X_ne_zero
    · rw [Polynomial.natTrailingDegree_X_pow]
  apply Light.unit_arc ht (by omega) (by omega) (by decide) he
  · simp [weight,h.jn]
  · rcases hr with rfl|rfl <;> decide +kernel

end J2.TwoTwenty
