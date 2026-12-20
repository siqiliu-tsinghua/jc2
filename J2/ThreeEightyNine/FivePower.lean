module

public import J2.ThreeEightyNine.FiveChoice

/-! # Testing powers of the quintic against arbitrary polynomial moments -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {H L F : K[X]} {l d e : ℕ} {M W : K[X]} {r : K}

def mark (A : K) (H : K[X]) := pack 5 H + MvPolynomial.C (-A)

def difference (T : ℕ → Plane K) (A : K) (H : K[X]) : ℕ → ℕ → K[X] → K
  | 0, i, F => row T i F
  | k+1, i, F => difference T A H k i (F*H) - A * difference T A H k (i-1) F

namespace Five

omit [CharZero K] [IsAlgClosed K] in
theorem power (g : Five P Q R T f J A) (hf : F.natDegree ≤ d) (hh : H.natDegree ≤ 5)
    (hi : i ≤ 136) (hk : k ≤ i) (hl : l+5*i = 1915+d+5*k) :
    Tested P Q 5 (pack d F * mark A H^k) l (difference T A H k i F) := by
  induction k generalizing F d i with
  | zero =>
    rw [difference,pow_zero,mul_one]
    exact g.on_ray hf hi (by omega)
  | succ k ih =>
    have hp := ih (natDegree_mul_le.trans (Nat.add_le_add hf hh)) hi (by omega) (by omega)
    have hq := (ih hf (show i-1 ≤ 136 by omega) (by omega) (by omega)).scale (-A)
    rw [pack_mul hf hh] at hp
    rw [difference,sub_eq_add_neg,← neg_mul,pow_succ',
      show pack d F * (mark A H * mark A H^k) =
        pack d F * pack 5 H * mark A H^k + MvPolynomial.C (-A)*(pack d F * mark A H^k)
        by unfold mark; ring]
    exact hp.add hq

omit [CharZero K] [IsAlgClosed K] in
theorem cancel (g : Five P Q R T f J A) (hh : H.natDegree ≤ 5)
    (hb : Balanced T A H) (hj : j ≤ 4) (hi : i < 3) :
    Tested P Q 5 (y K^j * mark A H) (1902+i) 0 := by
  have hX : (X^j : K[X]).natDegree ≤ j := (natDegree_X_pow j).le
  have he : pack j (X^j) = y K^j := by simpa using pack_single j j (1:K)
  by_cases h : j = 2+i
  · have hv := g.power (l:=1902+i) hX hh (show 4 ≤ 136 by decide)
      (show 1 ≤ 4 by decide) (by omega)
    rw [he,pow_one] at hv
    change Tested _ _ _ _ _ (row T 4 (X^j*H) - A * row T 3 (X^j)) at hv
    rwa [mul_comm (X^j),hb j hj,sub_self] at hv
  have h₁ := g.beside (l:=1902+i) (natDegree_mul_le.trans (Nat.add_le_add hX hh))
    (by omega) (by unfold Nat.ModEq; omega)
  have h₂ := (g.beside (l:=1902+i) hX (by omega) (by unfold Nat.ModEq; omega)).scale (-A)
  have ht := h₁.add h₂
  rw [pack_mul hX hh,he,mul_zero,add_zero,mul_comm (MvPolynomial.C _),← mul_add] at ht
  exact ht

theorem third_order (g : Five P Q R T f J A) (hh : H.natDegree ≤ 5)
    (hb : Balanced T A H) (hz : z^5 = A) {c d : K} (hd : Deep P z c d) :
    x K^3 ∣ chart z c d (mark A H) := by
  apply g.contact _ hz hd
  intro i hi u _
  have h (j : ℕ) (hj : j ≤ 4) := g.cancel hh hb hj hi
  have ht := ((((h 4 le_rfl).add ((h 3 (by decide)).scale u)).add
    ((h 2 (by decide)).scale (u^2))).add ((h 1 (by decide)).scale (u^3))).add
    ((h 0 (by decide)).scale (u^4))
  simpa only [selector,add_mul,mul_assoc,mul_zero,add_zero] using ht

end Five

end J2.ThreeEightyNine.Eights
