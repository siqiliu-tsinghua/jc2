module

public import J2.Coefficients.Horizontal
public import J2.Residue.Unpad

/-! # Clearing an unknown factor under a linear degree bound -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q R : Plane K} {d a b : ℤ} {i j m n : ℕ}

theorem Bound.unpad_dir (h : Bound (dir a b) (x K^m*P) d) :
    Bound (dir a b) P (d-m*a) := by
  intro w hw
  have hn : entry (x K^m*P) (w 0+m) (w 1) ≠ 0 := by
    rw [Residue.entry_pad,entry,idx_eta]
    exact mem_support_iff.mp hw
  have hh := h _ (mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,Nat.cast_add,add_mul] at hh
  rw [wt_dir]
  omega

theorem Bound.coeffX_le (h : Bound (dir a b) P d) (hb : 0 ≤ b) (hi : d < i*a+(j+1:ℤ)*b) :
    (coeffX P i).natDegree ≤ j := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeffX_coeff]
  by_contra hn
  have ht := h _ (mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at ht
  have := mul_le_mul_of_nonneg_right (show (j:ℤ)+1 ≤ k by omega) hb
  omega

/-- The first n rows of R vanish if the corresponding rows of its product
with P have degree strictly below the degree of the border of P. -/
theorem Bound.clear_factor (h : Bound (dir (-1) b) (x K^n*Q-P*R) d)
    (hb : 0 ≤ b) (hp : border P ≠ 0) (hd : d+n ≤ (border P).natDegree*b) :
    ∃ S, R = x K^n*S ∧ Bound (dir (-1) b) (Q-P*S) (d+n) := by
  induction n generalizing R d with
  | zero => exact ⟨R,by simp,by simpa using h⟩
  | succ n ih =>
    have he : border R = 0 := by
      by_contra hn
      let j := (border (P*R)).natDegree
      have hr : border (P*R) ≠ 0 := by rw [map_mul];exact mul_ne_zero hp hn
      have hx : (border (x K^(n+1)*Q-P*R)).coeff j ≠ 0 := by
        rw [map_sub,map_mul,map_pow,border_x,zero_pow (by omega : n+1 ≠ 0),zero_mul,zero_sub,
          Polynomial.coeff_neg,neg_ne_zero]
        exact Polynomial.leadingCoeff_ne_zero.mpr hr
      rw [border_coeff] at hx
      have hh := h _ (mem_support_iff.mpr hx)
      rw [wt_dir,idx_left,idx_right] at hh
      have ht : (border P).natDegree ≤ j := by
        unfold j
        rw [map_mul,Polynomial.natDegree_mul hp hn]
        omega
      have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ht) hb
      omega
    obtain ⟨S,rfl⟩ := x_dvd he
    rw [pow_succ',mul_assoc,mul_left_comm P,← mul_sub] at h
    have h' : Bound (dir (-1) b) (x K^1 * (x K^n*Q-P*S)) d := by rwa [pow_one]
    obtain ⟨T,rfl,ht⟩ := ih (R := S) (d := d+1) (h'.unpad_dir.mono (by omega)) (by omega)
    exact ⟨T,by rw [pow_succ',mul_assoc],ht.mono (by omega)⟩

end J2
