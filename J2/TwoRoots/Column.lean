module

public import J2.TwoRoots.Source
public import J2.Poles.Forced
public import J2.Residue.Regular

/-! # The column chart with the full polynomial translation retained -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q H U V F G : Plane K} {z : K}
  {g r s M B u D c k γ : ℕ}

def Moved (P Q F G : Plane K) : Prop :=
  ∃ p : Polynomial K, p.eval 0 ≠ 0 ∧ F = subst (x K) (y K+along p) P ∧
    G = subst (x K) (y K+along p) Q

theorem Moved.center (P Q : Plane K) (hz : z ≠ 0) :
    Moved P Q (subst (x K) (y K+C z) P) (subst (x K) (y K+C z) Q) :=
  ⟨Polynomial.C z,by simpa,by simp,by simp⟩

theorem Moved.shift (h : Moved P Q F G) (z : K) (hi : 0 < k) :
    Moved P Q (subst (x K) (shiftY k z) F) (subst (x K) (shiftY k z) G) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  refine ⟨Polynomial.C z*Polynomial.X^k+p,by simpa [hi.ne'],?_,?_⟩ <;>
    simp [subst_subst,subst_along,shiftY,add_assoc]

theorem Moved.path (h : Moved P Q F G) (path : Shifts r s c k F G U V) :
    Moved P Q U V := by
  induction path with
  | refl => exact h
  | push _ t _ _ _ ih => exact ih.shift _ t.ap

theorem Branch.column_input [CharZero K] (h : Branch P Q H z g r s M B u 1 D c k)
    (hγ : γ = u+1) (he : D+g = B*γ) :
    ∃ U V, Moved (reindex (mixed u 1) (↑(r*D:ℕ)) 1 P)
        (reindex (mixed u 1) (↑(s*D:ℕ)) 1 Q) U V ∧
      Chart U V r s D c k ∧ Level (dir 1 γ) U (r*B) ∧ Level (dir 1 γ) V (s*B) ∧
      (border U).natDegree = r*B := by
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  have hu := h.leading_left.bound
  have hv := h.leading_right.bound
  rw [Nat.cast_one] at hu hv hf hg
  have hz := pow_ne_zero u h.root_ne
  have h₁ := h.chart
  have hb := h₁.bound
  have hc : (c:ℤ) = (u:ℤ)-1 := by have := h.edge.up; have := h.edge.sum; omega
  have hm := column_source hu hv hj
  rw [Int.cast_one,← hc,← Nat.cast_add,← add_mul,← Nat.cast_sub hb,Int.toNat_natCast] at hm
  have hn : profile 1 H ≠ 0 := h.col_ne
  have hh : (profile 1 H).rootMultiplicity (z^u) = k := h.col_order
  refine ⟨_,_,Moved.center _ _ hz,⟨h₁.left,h₁.right,h₁.coprime,h₁.dp,h₁.heavy,hb,
    starts_reindex hu hp hf hn hh,starts_reindex hv hq hg hn hh,_,
    mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hJ,centerFace_source hm _⟩,?_,?_,?_⟩
  · have ht := hu.column
    rw [h.degrees.left,← Nat.cast_add,show r*D+r*g = r*B*γ by rw [← mul_add,he,mul_assoc]] at ht
    unfold Level
    rw [dir_one,← Nat.cast_mul]
    simp only [hγ,Nat.cast_add,Nat.cast_one] at ht ⊢
    exact ht.subst (bound_x _ _) (bound_center (by rw [dir_one]; omega) _)
  · have ht := hv.column
    rw [h.degrees.right,← Nat.cast_add,show s*D+s*g = s*B*γ by rw [← mul_add,he,mul_assoc]] at ht
    unfold Level
    rw [dir_one,← Nat.cast_mul]
    simp only [hγ,Nat.cast_add,Nat.cast_one] at ht ⊢
    exact ht.subst (bound_x _ _) (bound_center (by rw [dir_one]; omega) _)
  · rw [border_subst,hu.border_reindex,hf,map_add,border_y,border_C,Polynomial.natDegree_comp,
      Polynomial.natDegree_X_add_C,mul_one]
    change (col _).natDegree = _
    rw [map_mul,map_pow,col_C,Polynomial.natDegree_C_mul hp,Polynomial.natDegree_pow,h.col_degree]

end J2
