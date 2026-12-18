module

public import J2.Seven360.Fourth.Affine

/-! # Normalizing the derivative conditions at both endpoints -/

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


open Check
variable [CharZero K] {σ τ : ℕ → K} {e : K}

omit [CharZero K] in
theorem linear_delta (N : K[X]) (h : N.natDegree ≤ 1) (a b z : K) :
    (b-a)*(derivative N).eval z = N.eval b-N.eval a := by
  have he : N = C (N.coeff 0)+C (N.coeff 1)*X := by
    simpa [Finset.sum_range_succ] using N.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
  rw [he]
  simp [derivative_mul]
  ring

theorem left_slope (x : Sample M A N H L a (a-b) J d σ)
    (y : Sample M A N H L b (b-a) J e τ) (hab : a ≠ b)
    (hx : Moves M A N H L a (a-b)⁻¹ u w)
    (hd : (derivative (determinant N H L)).eval a = 0) (hn : N.natDegree ≤ 1) :
    let s := Clock.sample σ
    let t := Clock.sample τ
    s.H*s.k*((b-a)*(derivative M).eval a/M.eval a) =
      s.B*s.k-13*s.F*t.k*(M.eval b/M.eval a)*(e/d)^5 := by
  have h := x.slope hx hd
  dsimp only at h ⊢
  have hh := linear_delta N hn a b a
  rw [x.fifth,y.fifth] at hh
  rw [x.fifth] at h
  have he := sub_ne_zero.mpr hab.symm
  rw [← neg_sub b a,inv_neg] at h
  have hu := x.unit
  have hv := x.dn
  unfold Clock.Sample.B
  simp only [Clock.sample] at h ⊢
  field_simp at h ⊢
  linear_combination h - 13*(value σ 257*(value σ 269-value σ 271))*hh

theorem right_slope (x : Sample M A N H L a (a-b) J d σ)
    (y : Sample M A N H L b (b-a) J e τ) (hab : a ≠ b)
    (hy : Moves M A N H L b (b-a)⁻¹ u w)
    (hd : (derivative (determinant N H L)).eval b = 0) (hn : N.natDegree ≤ 1) :
    let s := Clock.sample σ
    let t := Clock.sample τ
    t.H*t.k*((b-a)*(derivative M).eval b/M.eval a)*(e/d)^5 =
      -t.B*t.k*(M.eval b/M.eval a)*(e/d)^5+13*t.F*s.k := by
  have h := y.slope hy hd
  dsimp only at h ⊢
  have hh := linear_delta N hn a b b
  rw [x.fifth,y.fifth] at hh
  rw [y.fifth] at h
  have he := sub_ne_zero.mpr hab.symm
  have hu := x.unit
  have hv := x.dn
  unfold Clock.Sample.B
  simp only [Clock.sample] at h ⊢
  field_simp at h ⊢
  linear_combination h - 13*(value τ 257*(value τ 269-value τ 271))*hh

end Fourth

end J2.Seven360
