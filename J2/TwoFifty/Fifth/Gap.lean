module

public import J2.TwoFifty.Fifth.Lift
public import J2.Approx.Overlap

/-! # Missing terms below the fourth row of the common root -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q S : Plane K}
    {J z : K} {n i j u : ℕ}

omit [CharZero K] [IsAlgClosed K] in
private theorem flip (hq : Level (dir 1 2) Q 50) (n : ℕ) :
    invert 2 (10*(5*n+4)) (y K^40*Q^n) = y K^40*(invert 2 50 Q)^n := by
  let w := dir 1 2
  have hy := (bound_y K w).pow 40
  have ht : reindex w (↑(40:ℕ)*w 1) 1 (y K^40) = y K^40 := by
    rw [show y K^40 = MvPolynomial.monomial (idx 0 40) 1 by simp [monomial_pair],
      reindex_monomial,wt_idx,idx_right]
    norm_num [w]
  change Level w Q 50 at hq
  change reindex w (↑(10*(5*n+4):ℕ)*w 1) 1 _ = y K^40*(reindex w (↑(50:ℕ)*w 1) 1 Q)^n
  rw [show (↑(10*(5*n+4):ℕ):ℤ)*w 1 = ↑(40:ℕ)*w 1 + n*(↑(50:ℕ)*w 1) by
    push_cast; ring,hy.reindex_mul (hq.pow n),ht,hq.reindex_pow]

theorem Pair.gap (h : Pair P Q z J) (hq : Level (dir 1 2) Q 50)
    (hh : ¬∃ b, PureRow (dir 1 2) Q 50 b) (hn : 0 < n) (he : 2 ∣ n)
    (hs : border S = X^(4*n+4)*(X+C z)^n) (hl : Level (dir 1 2) S (5*n+4))
    (hd : x K^(precision n) ∣ y K^40*Q^n-S^10)
    (hi : i < precision n) (hu : u < 5*n+2) (hj : j < 4)
    (ht : i+u+j*2 = (5*n+4)*2) : entry S i j = 0 := by
  obtain ⟨T,hm,hT,hv⟩ := h.backward hq hh hn he
  have hp : Level (dir 1 2) (y K^40*Q^n) (10*(5*n+4)) := by
    convert ((bound_y K _).pow 40).mul (hq.pow n) using 1
    push_cast; ring
  have ht' : Level (dir 1 2) (y K^4*T) (5*n+4) := by
    convert ((bound_y K _).pow 4).mul hT using 1
    push_cast; ring
  have hS : MonicY S (5*n+4) := by
    apply top hl (by decide)
    · rw [hs]
      exact (monic_X_pow _).mul ((monic_X_add_C _).pow _)
    rw [hs,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_add_C_ne_zero _))]
    simp; omega
  have hY : MonicY (y K^4*T) (5*n+4) := by
    rw [add_comm]
    exact MonicY.mul ⟨bound_y_pow _ _,by rw [slice_y_pow,ite_eq_left rfl]⟩ hm
  have hv' : x K^(5*n+2) ∣ invert 2 (10*(5*n+4)) (y K^40*Q^n)-(y K^4*T)^10 := by
    rw [flip hq,mul_pow,← pow_mul,show 4*10=40 from rfl,← mul_sub]
    exact hv.mul_left _
  rw [Approx.overlap (γ := 2) (by decide) (by decide : 0 < 10) hp hl ht' hS hY hd hv' hi hu ht,
    ← slice_coeff,slice_mul]
  have hh' (l : ℕ) (hl' : l ∈ Finset.range (j+1)) : slice (y K^4) l = 0 := by
    rw [slice_y_pow,ite_eq_right (by have := Finset.mem_range.mp hl'; omega)]
  rw [Finset.sum_eq_zero (fun l hl' => by rw [hh' l hl',zero_mul]),coeff_zero]

end J2.TwoFifty.Fifth
