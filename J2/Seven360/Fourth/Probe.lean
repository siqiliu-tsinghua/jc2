module

public import J2.Seven360.Fourth.Pure

/-! # Top moments in a quadratically moving coordinate -/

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


def window (z b c : K) := vertical (pairBase z)-x K*(MvPolynomial.C b+x K*MvPolynomial.C c)

def probe (z b c : K) (j k : ℕ) := y K^j*window z b c^k

theorem window_initial (z b c : K) : border (window z b c) = pairBase z := by
  simp [window]

theorem border_factors (P : Plane K) (k i : ℕ) :
    border P^(k-i) ∣ coeffX (P^k) i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',coeffX_mul]
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases he : j = 0
    · subst j
      rw [coeffX_zero,Nat.sub_zero]
      refine (pow_dvd_pow _ (by omega : k+1-i ≤ k-i+1)).trans ?_
      rw [pow_succ']
      exact mul_dvd_mul (dvd_refl _) (ih _)
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : k+1-i ≤ k-(i-j))).trans (ih _)) _

theorem window_zero (z c : K) (k : ℕ) : coeffX (window z 0 c^k) 1 = 0 := by
  have he : x K^2 ∣ window z 0 c-vertical (pairBase z) := by
    refine ⟨-MvPolynomial.C c,?_⟩
    simp [window]
    ring
  have hh := coeffX_eq (he.trans (sub_dvd_pow_sub_pow _ _ k)) (by decide : 1 < 2)
  rw [hh,← map_pow,coeffX_vertical,ite_eq_right one_ne_zero]

theorem map_mul_probe (z b c : K) (j k : ℕ) :
    border (probe z b c j k) = X^j*pairBase z^k := by
  simp [probe,window_initial]

theorem probe_high [CharZero K] [IsAlgClosed K] (hz : z ≠ -z)
    (h : Sites 20 P Q f J {z,-z} M) (t : Grid P Q Z {z,-z})
    (hi : i ≤ 3) (hk : 2*i ≤ k ∨ b = 0 ∧ 2*i ≤ k+1) (j : ℕ) :
    measure Z z (probe z b c j k) (4+i) =
      Diagonal.read (pairBase z^7) (X^j*pairBase z^k*coeffX Z (4+i)) := by
  apply Diagonal.read_congr ((base_monic z).pow 7) (by rw [base_count];decide)
  rw [coeffX_mul,Finset.sum_range_succ',coeffX_zero,map_mul_probe, Nat.sub_zero,
    add_sub_cancel_right]
  apply Finset.dvd_sum
  intro n hn
  rw [Finset.mem_range] at hn
  have hw := border_factors (window z b c) k (n+1)
  rw [window_initial] at hw
  rw [probe,← vertical_X,← map_pow,coeffX_vertical_mul]
  by_cases he : b = 0 ∧ n = 0
  · rw [he.1,he.2,window_zero,mul_zero,zero_mul]
    exact dvd_zero _
  have hd := t.dvd h (i := 4+i-(n+1)) (k := 14-2*(4+i-(n+1))) (by omega)
  rw [base_pair hz] at hd
  have hs : 2*i ≤ k ∨ 0 < n ∧ 2*i ≤ k+1 := hk.imp_right fun e =>
    ⟨Nat.pos_of_ne_zero (fun h => he ⟨e.1,h⟩),e.2⟩
  refine (pow_dvd_pow _ (by omega : 7 ≤ k-(n+1)+(14-2*(4+i-(n+1))))).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right hw _) hd

end Fourth

end J2.Seven360
