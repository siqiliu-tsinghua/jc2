module

public import J2.ExtraTwentyThree.Focus
public import J2.RationalMinors.Extreme
public import J2.Transfer.Infinity
public import J2.Residue.Horizontal
public import J2.HorizontalStep.Negative

/-! # An additional pole is necessary at a horizontal point of mass at least seven -/

@[expose] public section
noncomputable section
namespace J2.ExtraTwentyThree
open Polynomial Residue Poles Minors TwentyThree

variable {K : Type*} [Field K] {P Q B R G T : Plane K}
    {A f g : K[X]} {z w J a b : K} {i j m n : ℕ} {M : ℕ → K[X]}
open scoped Classical
variable [CharZero K] [IsAlgClosed K]

def left (P : Plane K) := reindex (dir (-1) 3) 16 1 P
def right (Q : Plane K) := reindex (dir (-1) 3) 24 1 Q

/-- The two-by-two determinant has order of decay at least twelve
at infinity and a pole of order eleven at the chosen horizontal root. -/
theorem loss (hj : Keller P Q) (hp : Bound (axis 1) P 56)
    (ht : slice P 56 ≠ 0) (hd : (slice P 56).natDegree = 168)
    (hh : (slice P 56).rootMultiplicity 0 = 152)
    (hi : Bound (dir 1 1) P 224) (hu : Bound (dir (-1) 3) P 16)
    (hv : Bound (dir (-1) 3) Q 24)
    (hn : (slice (left P) 56).eval 0 = 1)
    (h : Marked 28 (center w (left P)) (center w (right Q)) f J) :
    ∃ z : K, z ≠ 0 ∧ 14 ≤ (slice P 56).rootMultiplicity z ∧
      ∃ (j : ℕ) (A : K[X]) (S : Plane K), j ≤ 2 ∧ Fraction P (y K^j*Q) 56 A S ∧
        slice S 55 ≠ 0 ∧ (slice S 55).rootMultiplicity z < (A*slice P 56).rootMultiplicity z := by
  obtain ⟨A,L,ha,t⟩ := RationalMinors.rows (m := 56) (Q := Q) hp (by decide) ht 1
  have hne := mul_ne_zero ha ht
  obtain ⟨hD,h₀⟩ := t.origin hp (by decide) hu hv hn hne (by decide : 2 ≤ 1+1)
    (n := 100) (l := 17) (fun q hb => visible h q hb)
  have hf := t.infinity hj hp (by decide) hne (by decide) hD (k := 3) hd (by decide)
    hi (by decide)
  by_contra! he
  have hs : 2*(A*slice P 56).natDegree ≤ (principal L 2).det.natDegree+11 := by
    apply RationalMinors.single hne hD (by omega)
    intro z hz
    have ho := Cover.two_orders ht hz
    have hr := t.finite hj hp hne (by decide) hD (z := z) (by omega)
    by_cases h₁ : 14 ≤ (slice P 56).rootMultiplicity z
    · let D := (A*slice P 56).rootMultiplicity z
      have ht' (j : ℕ) (hj : j ≤ 2) : (X-C z)^D ∣ L j := by
        obtain ⟨S,hS,hL⟩ := t j hj
        rw [← hL]
        by_cases hn : slice S 55 = 0
        · rw [hn]; exact dvd_zero _
        exact (le_rootMultiplicity_iff hn).mp (he z hz h₁ j A S hj hS hn)
      apply (le_rootMultiplicity_iff hD).mpr
      rw [second_det,show 2*D = D+D by omega,pow_add]
      exact dvd_sub (mul_dvd_mul (ht' 0 (by decide)) (ht' 2 (by decide)))
        (mul_dvd_mul (ht' 1 (by decide)) (ht' 1 (by decide)))
    omega
  omega

end J2.ExtraTwentyThree
