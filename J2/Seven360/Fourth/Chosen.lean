module

public import J2.Seven360.Fourth.DoubleRead

/-! # The last two measured coefficients and the first absent one -/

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


def observed (Z : Plane K) (z b c : K) (i j k : ℕ) :=
  measure Z z (probe z b c j k) (4+i)

structure Chosen (Z : Plane K) (z b c : K) (i : ℕ) (R : K[X]) : Prop where
  top : ∀ j, observed Z z b c i j (2*i) = Diagonal.read (pairBase z) (X^j*R)
  near : b = 0 → ∀ j, observed Z z b c i j (2*i-1) = Diagonal.read (pairBase z^2) (X^j*R)
  late : ∀ j k, 2*i < k → observed Z z b c i j k = 0

theorem chosen [CharZero K] [IsAlgClosed K] (hz : z ≠ -z)
    (h : Sites 20 P Q f J {z,-z} M) (t : Grid P Q Z {z,-z}) (b c : K)
    (hi : 1 ≤ i) (hi' : i ≤ 3) (hk : 2*i+k = 6) (he : coeffX Z (4+i) = pairBase z^k*R) :
    Chosen Z z b c i R := by
  have hw (n j : ℕ) (hn : 2*i ≤ n ∨ b = 0 ∧ 2*i ≤ n+1) :
      observed Z z b c i j n =
        Diagonal.read (pairBase z^7) (pairBase z^(n+k)*(X^j*R)) := by
    rw [observed,probe_high hz h t hi' hn,he,pow_add]
    ring_nf
  refine ⟨fun j => ?_,fun hb j => ?_,fun j l hl => ?_⟩
  · rw [hw _ _ (Or.inl le_rfl),hk,show pairBase z^7 = pairBase z^6*pairBase z from pow_succ _ _]
    exact Diagonal.read_mul (base_monic _) (by rw [base_degree];decide) ((base_monic _).pow _) _
  · rw [hw _ _ (Or.inr ⟨hb,by omega⟩),show 2*i-1+k = 5 by omega,
      show pairBase z^7 = pairBase z^5*pairBase z^2 from pow_add (pairBase z) 5 2]
    exact Diagonal.read_mul ((base_monic _).pow _) (by rw [base_count];decide)
      ((base_monic _).pow _) _
  rw [hw _ _ (Or.inl hl.le)]
  exact Diagonal.read_zero ((base_monic _).pow _) (dvd_mul_of_dvd_left
    (pow_dvd_pow _ (by omega : 7 ≤ l+k)) _)

theorem chosen_zero [CharZero K] [IsAlgClosed K] (hz : z ≠ -z)
    (h : Sites 20 P Q f J {z,-z} M) (t : Grid P Q Z {z,-z}) (b c : K)
    (he : coeffX Z 4 = pairBase z^6*A) :
    observed Z z b c 0 0 0 = Diagonal.read (pairBase z) A ∧
    ∀ k, 0 < k → observed Z z b c 0 0 k = 0 := by
  have hw (k : ℕ) : observed Z z b c 0 0 k =
      Diagonal.read (pairBase z^7) (pairBase z^(k+6)*A) := by
    rw [observed,probe_high hz h t (by decide) (Or.inl (by omega)),pow_zero,one_mul,
      show 4+0 = 4 from rfl,he,pow_add,mul_assoc]
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hw,zero_add,show pairBase z^7 = pairBase z^6*pairBase z from pow_succ _ _]
    exact Diagonal.read_mul (base_monic _) (by rw [base_degree];decide) ((base_monic _).pow _) _
  rw [hw]
  exact Diagonal.read_zero ((base_monic _).pow _) (dvd_mul_of_dvd_left
    (pow_dvd_pow _ (by omega : 7 ≤ k+6)) _)

end Fourth

end J2.Seven360
