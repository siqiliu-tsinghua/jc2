module

public import J2.Octuple363.Assemble

/-! # Moment relations after constant normalization -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial Poles Residue
open scoped Classical

open Fold (Series Kernel jacWeight scale)
variable {K : Type*} [Field K] {F G W : Series K} {k m n d t : ℕ}
variable {P Q R : Plane K} {u v : ℕ} {a : K} {L : ℕ → Plane K}
variable {b J : K} {R' : ℕ → Plane K}

theorem normalize_divide (h : x K^(3*n+3) ∣ y K^8*Q^(2*n)-P^(3*n)*R) (c : K) :
    x K^(3*n+3) ∣ y K^8*(MvPolynomial.C (c^11)*Q)^(2*n) -
      (MvPolynomial.C (c^7)*P)^(3*n)*(MvPolynomial.C (c^n)*R) := by
  simp only [map_pow,mul_pow,← pow_mul]
  convert dvd_mul_of_dvd_right h (MvPolynomial.C c^(11*(2*n))) using 1
  rw [mul_sub,mul_mul_mul_comm (MvPolynomial.C c ^ _) (P ^ _),← pow_add,
    show 7*(3*n)+n = 11*(2*n) by ring,mul_left_comm]

variable [CharZero K] [IsAlgClosed K]

def normalize (b : K) (R : ℕ → Plane K) (n : ℕ) := MvPolynomial.C ((b⁻¹)^n)*R n

theorem Board.laws (h : Board P Q b J)
    (w : ∀ n, n ≤ 4 → Patch P Q (R' n) b n (3*n+3)) (A B : Plane K) :
    ∃ a, Laws (chartList A B (normalize b R') a) := by
  let Y (n : ℕ) := x K^(12-3*n)*R' n
  have hy (n : ℕ) (hn : n ≤ 4) : Sample P Q (Y n) := h.sample (w n hn) (by omega)
  have hz (n : ℕ) (hn : n ≤ 3) : entry (Y n) 12 7 = 0 := (w n (by omega)).vanish (by omega) hn
  have ht (n : ℕ) (hn : n ≤ 4) (i j : ℕ) : entry (Y n) (12+i) j = entry (R' n) (3*n+i) j := by
    dsimp only [Y]
    rw [show 12+i = 3*n+i+(12-3*n) by omega,entry_pad]
  by_cases h₄ : entry (Y 4) 12 7 = 0
  · refine ⟨0,chart_laws (.inl ?_)⟩
    rw [normalize,entry_scale,← ht 4 (by decide) 0,h₄,mul_zero]
  by_cases h₁ : entry (Y 1) 13 5 = 0
  · refine ⟨0,chart_laws (.inr (.inl ?_))⟩
    rw [normalize,entry_scale,← ht 1 (by decide) 1,h₁,mul_zero]
  let c := -entry (Y 1) 14 3 / entry (Y 1) 13 5
  refine ⟨c,chart_laws (.inr (.inr ⟨?_,?_⟩))⟩
  · intro n _ hn
    have hv := (hy n (by omega)).zero h (hz n hn)
    rw [normalize,entry_scale,← ht n (by omega) 1,hv,mul_zero]
  intro n _ hn
  have hr := Sample.ratio h (hy 1 (by decide)) (hz 1 (by decide)) h₁
    (hy 4 (by decide)) h₄ (hy n hn)
  rw [normalize,entry_scale,entry_scale,← ht n hn 2,← ht n hn 1,mul_left_comm c,← mul_add,
    show entry (Y n) (12+2) 3+c*entry (Y n) (12+1) 5=0 from hr,mul_zero]

end J2.Octuple363
