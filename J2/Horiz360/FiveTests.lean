module

public import J2.RatioMoment.Heavy
public import J2.RatioMoment.Affine
public import J2.FivePair.Finish

/-! # The simultaneous residue tests of orders five, six and nine -/

@[expose] public section
noncomputable section
namespace J2.Horiz360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open RatioMoment MomentOrder

omit [CharZero K] [IsAlgClosed K] in
theorem shifted (h : Control (P^k) (Q^k) m E F)
    (hi : i < N) (hq : ∀ j < i, Quiet (P^k) (Q^k) N j)
    (hh : F*m+(d+1)*E < i*m+E*m) (z : K) :
    AtIndex ((center z P)^k) (y K^d*(center z Q)^k) m N i 0 := by
  have ha := h.affine hi hq (natDegree_X_pow d).le hh z
    (one_ne_zero (α := K)) (one_ne_zero (α := K)) 1
  simpa [dilate,subst_id] using ha

theorem first_six (h : Heavy 4 5 4 3 12 5 1 1 1 P Q f J z) :
    (∀ j < 2, AtIndex (center z P) (y K^j*center z Q) 48 256 5 0) ∧
    (∀ j < 5, AtIndex (center z P) (y K^j*center z Q) 48 256 6 0) := by
  have hs := h.count
  have hq := quiet_group h.toFace h.window h.masses (by decide) (by decide)
    (by decide) (by decide +kernel) (a := 3) (b := 4) (by decide) rfl
    (L := 2) (by omega) (i := 5) (N := 256) (by decide) (by decide)
    (by decide) (by decide +kernel)
  constructor
  · intro j hj
    simpa only [pow_one] using shifted h.window (i := 5) (N := 256) (by decide)
      (fun w hw => hq w (by omega)) (d := j) (by omega) z
  intro j hj
  simpa only [pow_one] using shifted h.window (i := 6) (N := 256) (by decide)
    (fun w hw => hq w (by omega)) (d := j) (by omega) z

theorem next_nine (h : Heavy 4 5 4 3 12 5 1 2 2 P Q f J z) :
    ∀ j < 2, AtIndex ((center z P)^2) (y K^j*(center z Q)^2) 96 256 9 0 := by
  have hs := h.count
  have hq := quiet_group h.toFace h.window h.masses (by decide) (by decide)
    (by decide) (by decide +kernel) (a := 3) (b := 4) (by decide) rfl
    (L := 2) (by omega) (i := 8) (N := 256) (by decide) (by decide)
    (by decide) (by decide +kernel)
  intro j hj
  exact shifted h.window (i := 9) (N := 256) (by decide)
    (fun w hw => hq w (by omega)) (d := j) (by omega) z

end J2.Horiz360
