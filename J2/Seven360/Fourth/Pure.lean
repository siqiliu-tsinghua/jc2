module

public import J2.Seven360.Fourth.Measure

/-! # Exclusion in the regular exterior chart -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


def Regular (Z : Plane K) (z : K) (U V W : K[X]) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 3 → ∀ j, j+i ≤ 16 →
    measure Z z (y K^j) (4+i) = (X^(5-i)*Diagonal.contribution U V W j).coeff j

theorem tail_square (z : K) (P : K[X]) (n : ℕ) (hn : 2 ≤ n) :
    pairBase z^2 ∣ P-P %ₘ pairBase z^n := by
  rw [← neg_sub,dvd_neg]
  exact (pow_dvd_pow _ hn).trans (dvd_modByMonic_sub ..)

theorem Interior.global_regular [CharZero K] [IsAlgClosed K]
    (t : Interior P Q f M A N H L J z) (r : Rows Z (nodes {z,-z}) A N H L)
    {U V W : K[X]} (h : Regular Z z U V W) : False := by
  rw [base_pair t.distinct] at r
  obtain ⟨h₀,u⟩ := Diagonal.combined (base_monic z) (base_degree z)
    (A := U) (B := V) (L := W) (P := N) (m := 3) (n := 5) (k := 4) rfl (by decide) (by
      intro j hj
      rw [← weighted_read r.first rfl (by decide) j]
      exact h 1 (by decide) (by decide) j (by omega))
  obtain ⟨h₁,v⟩ := Diagonal.combined (base_monic z) (base_degree z)
    (A := U) (B := V) (L := W) (P := H) (m := 5) (n := 9) (k := 3) rfl (by decide) (by
      intro j hj
      rw [← weighted_read r.second rfl (by decide) j]
      exact h 2 (by decide) (by decide) j (by omega))
  obtain ⟨h₂,w⟩ := Diagonal.combined (base_monic z) (base_degree z)
    (A := U) (B := V) (L := W) (P := L) (m := 7) (n := 13) (k := 2) rfl (by decide) (by
      intro j hj
      rw [← weighted_read (show coeffX Z 7 = pairBase z^0*L by rw [r.third,pow_zero,one_mul])
        rfl (by decide) j]
      exact h 3 (by decide) (by decide) j (by omega))
  exact t.regular ⟨tail_square z N 3 (by decide),tail_square z H 5 (by decide),
    tail_square z L 7 (by decide)⟩ h₀ (Diagonal.regular h₀ h₁ h₂ u v w)

end Fourth

end J2.Seven360
