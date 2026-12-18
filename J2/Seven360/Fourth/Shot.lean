module

public import J2.Seven360.Fourth.Block
public import J2.Seven360.Fourth.Diagonal.Collapse

/-! # Combining the two terms of the satellite in the quadratic chart -/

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


def square (z b c : K) (L : K[X]) :=
  L^2-C (z^2)*X^2-C b*X^3-C c*X^4

def shot (z b c : K) (j k : ℕ) (L : K[X]) :=
  L^j*square z b c L^k

def Shifted (Z : Plane K) (z b c : K) (L B D : K[X]) : Prop :=
  ∀ i j k, i ≤ 3 → j ≤ 1 → (i = 0 → j = 0) → 2*k+j+i ≤ 16 →
    observed Z z b c i j k =
      (X^5*(shot z b c j k L*B+shot z b c j k (L+X^6)*D)).coeff (2*k+j+i)

def Aligned (Z : Plane K) (z b c : K) (L B : K[X]) : Prop :=
  ∀ i j k, i ≤ 3 → j ≤ 1 → (i = 0 → j = 0) → 2*k+j+i ≤ 16 →
    observed Z z b c i j k =
      (X^5*(B*shot z b c j k L)).coeff (2*k+j+i)

theorem shot_move (z b c : K) (j k : ℕ) (L : K[X]) :
    X^6 ∣ shot z b c j k (L+X^6)-shot z b c j k L := by
  have he : X^6 ∣ L+X^6-L := by simp
  have hh : X^6 ∣ square z b c (L+X^6)-square z b c L := by
    simp only [square,sub_sub_sub_cancel_right]
    exact he.trans (sub_dvd_pow_sub_pow ..)
  unfold shot
  convert dvd_add (dvd_mul_of_dvd_left (he.trans (sub_dvd_pow_sub_pow _ _ j))
    (square z b c (L+X^6)^k)) (dvd_mul_of_dvd_right (hh.trans (sub_dvd_pow_sub_pow _ _ k))
    (L^j)) using 1
  ring

theorem Shifted.early (p : Shifted Z z b c L B D) (hi : i ≤ 1) (hj : j ≤ 1)
    (h : i = 0 → j = 0) (hd : 2*k+j+i ≤ 6) :
    observed Z z b c i j k = (X^5*((B+D)*shot z b c j k L)).coeff (2*k+j+i) := by
  rw [p i j k (by omega) hj h (by omega)]
  apply sub_eq_zero.mp
  rw [← coeff_sub,← mul_sub]
  refine X_pow_dvd_iff.mp ?_ _ (by omega : 2*k+j+i < 11)
  rw [show 11 = 5+6 from rfl,pow_add]
  apply mul_dvd_mul (dvd_refl _)
  convert dvd_mul_of_dvd_right (shot_move z b c j k L) D using 1
  ring

theorem Shifted.reduce (p : Shifted Z z b c L B D) (h : (B+D).eval 0 ≠ 0) :
    ∃ U, U.eval 0 = L.eval 0 ∧ Aligned Z z b c U (B+D) := by
  obtain ⟨U,hu,he⟩ := Diagonal.mix h L
  refine ⟨_,he,fun i j k hi hj he h₁ => ?_⟩
  rw [p _ _ _ hi hj he h₁]
  have hs := (((hu.pow 2).sub (Diagonal.mix_constant (C (z^2)*X^2))).sub
      (Diagonal.mix_constant (C b*X^3))).sub (Diagonal.mix_constant (C c*X^4))
  exact ((hu.pow j).mul (hs.pow k)).coeff h₁

end Fourth

end J2.Seven360
