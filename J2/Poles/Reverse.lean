module

public import J2.Poles.Outer

/-! # Polynomial coordinates at the integral exterior ratio -/

@[expose] public section
noncomputable section
namespace J2

open MvPolynomial
variable {K : Type*} [Field K] {P Q : Plane K} {m n l c i j : ℕ}
  {f g : Polynomial K} {J : K} {a b E F L : ℤ}

theorem Bound.reverse_edge (h : Bound (dir 1 L) P E) (he : i+j*L = E) :
    entry (reindex (dir 1 L) E 1 P) i j = (border P).coeff j := by
  rw [border_coeff]
  exact h.reindex_entry (i := 0) (by simpa using he)

theorem Bound.reverse_slope (h : Bound (dir 1 L) P E)
    (hp : Bound (inward a b) P F) :
    Bound (dir b (b*L-a)) (reindex (dir 1 L) E 1 P) (b*E+F) := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  have ht := hp v hv
  rw [wt_inward] at ht
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h _ hv)),wt_dir]
  linear_combination ht

theorem reverse_source [CharZero K] (hp : Bound (dir 1 L) P E)
    (hq : Bound (dir 1 L) Q F)
    (hj : localJac E F P Q = C J*x K^i)
    (he : E+F-L-i = (j:ℤ)+1) :
    jac (reindex (dir 1 L) E 1 P) (reindex (dir 1 L) F 1 Q) = C J*x K^j := by
  have hw : dir 1 L = inward (-L) (-1) := by funext t; simp [inward]
  rw [hw] at hp hq ⊢
  have ht := inward_source hp hq hj
  rw [neg_one_mul,neg_one_mul,neg_add_cancel,neg_add_cancel,Int.cast_neg,Int.cast_one,
    neg_one_mul,map_neg,neg_mul,neg_one_mul,← sub_eq_add_neg,← sub_eq_add_neg,he,
    ← Nat.cast_succ,Int.toNat_natCast,pow_succ] at ht
  apply mul_right_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  rw [mul_assoc,← neg_inj,← ht]
  rw [jac,localJac,radial,radial,Int.cast_zero]
  ring

end J2
