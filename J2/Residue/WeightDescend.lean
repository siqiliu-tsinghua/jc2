module

public import J2.Residue.Multiplier
public import J2.Residue.Descend
public import J2.Cluster.Normalized

/-! # Tracking a polynomial weight through a split -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial Cluster

variable {K : Type*} [Field K] [IsAlgClosed K]
    {P Q U V H G T W : Plane K} {w z α : K} {r s k a b i j d M N : ℕ}

/-- Follow the actual support of a nonzero weighted residue. The translated
numerator keeps the multiplier, so this can be iterated through further splits. -/
theorem AtIndex.weight_child
    (h : AtIndex (focus a b (r*k) P) (G*focus a b (s*k) Q) (r*k) N i w)
    (hw : w ≠ 0) (hr : 0 < r) (hk : 0 < k) (t : Tie P Q r s k a b)
    (g : Split P Q H r s k a b) (hi : i < N) :
    ∃ (z v : K) (m : ℕ), v ≠ 0 ∧ 0 < m ∧ (col H).rootMultiplicity z = m ∧
      Value (center z (focus a b (r*k) P)) (center z (G*focus a b (s*k) Q)) (r*m) N i v := by
  obtain ⟨B,R,hB,he⟩ := h
  obtain ⟨z,m,U,W,hp,_,hx,hU,hW,hn⟩ := hB.pole (Nat.mul_pos hr hk) hi (he.trans_ne hw)
  obtain ⟨hm,_,⟨α,hα,hf⟩,_⟩ := g.normalized t
  rw [hf,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ hm.ne_zero)),
    rootMultiplicity_C,zero_add,order_pow hm.ne_zero,GD.unit_order (g.col_ne t.bp)] at hx
  subst m
  exact ⟨z,_,_,hn,Nat.pos_of_mul_pos_left hp,rfl,U,W,hU,hW,rfl⟩

theorem Carry.weight_child
    (h : Carry (center z P) (center z Q) U V α T)
    (hv : Value (center z P) (center z (G*Q)) (r*k) N i w)
    (hw : w ≠ 0) (hr : 0 < r) (hk : 0 < k) (t : Tie U V r s k a b)
    (g : Split U V H r s k a b)
    (ht : test a b z α (zoom a b T) G = x K^d*W)
    (hj : b*i+a*(r*k-1) = j+(a*(s*k)+d))
    (hn : a*(r*k)+(a*(s*k)+d+M) ≤ b*N) (hi : j < M) :
    ∃ (y v : K) (m : ℕ), v ≠ 0 ∧ 0 < m ∧ (col H).rootMultiplicity y = m ∧
      Value (center y (focus a b (r*k) U)) (center y (W*focus a b (s*k) V)) (r*m) M j v := by
  have hh : AtIndex (focus a b (r*k) U) (W*focus a b (s*k) V) (r*k) M j w :=
    h.descend hv (Nat.mul_pos hr hk) t.ap t.bp t.first t.second ht hj hn
  exact hh.weight_child hw hr hk t g hi

end J2.Residue
