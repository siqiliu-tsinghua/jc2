module

public import J2.Moment.BoxQuotient
public import J2.Approx.Reverse

/-! # Polynomial moment bounds for an arbitrary positive denominator power -/

@[expose] public section
noncomputable section
namespace J2.Moment
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {J : K} {m M n N p j d e k i t : ℕ}

theorem Box.power_moment [CharZero K] [IsAlgClosed K]
    (h : Box P m M) (g : Box Q n N) (hp : 0 < p) (hm : 0 < m)
    (hs : (slice (P^p) (p*M)).eval 0 = 1) (hd : p*m+d = n)
    (hf : p*M ≤ j+1+N) (hw : (j+1)*(p*m) < p*M)
    (hj : localJac m n P Q = C J*x K^e) (hc : (m:ℤ)+n-e = k+1) :
    ∃ W, Mark (P^p) (y K^j*Q) (p*M) W ∧ W.natDegree ≤ d := by
  have h₀ : Order (turn m M P) (turn n N Q) M N 1 := by
    refine ⟨C (-J)*y K^k,?_⟩
    rw [h.turn_eqn g hj hc]
    ring
  have h₁ : Power (turn m M P) (turn n N Q) M N 1 := by simpa using h₀.power 1
  apply (h.pow p).ratio_moment g hs (Nat.mul_pos hp hm) hd hf hw
  rw [h.turn_pow p]
  exact h₁.denominator hp

theorem Box.power_cutoff [CharZero K] [IsAlgClosed K]
    (h : Box P m M) (g : Box Q n N) (hp : 0 < p) (hm : 0 < m)
    (hs : (slice (P^p) (p*M)).eval 0 = 1) (hd : p*m+d = n)
    (hf : p*M ≤ j+1+N) (hw : (j+1)*(p*m) < p*M)
    (hj : localJac m n P Q = C J*x K^e) (hc : (m:ℤ)+n-e = k+1)
    (hi : d < i) (ht : i < t) :
    ∃ B R, Piece (P^p) (y K^j*Q) B R (p*M) t ∧ border B = border (P^p) ∧
      entry R i (p*M-1) = 0 := by
  obtain ⟨W,hW,hl⟩ := h.power_moment g hp hm hs hd hf hw hj hc
  obtain ⟨B,R,ha,hb,he⟩ := (hW.poly_unit hs).jet (by omega) (by omega : 0 < t)
  exact ⟨B,R,ha,hb,(he i ht).trans (Polynomial.coeff_eq_zero_of_natDegree_lt (hl.trans_lt hi))⟩

end J2.Moment
