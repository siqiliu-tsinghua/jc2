module

public import J2.Orbit360.Octic

/-! # Approximate units with one-sided support -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Residue

variable {K : Type*} [Field K] {P Q R B V H Z T U : Plane K}
    {a b m n i j k l t r N M : ℕ} {c v : K} {w : Weight} {e : ℤ}


def Close (n : ℕ) (P Q : Plane K) : Prop := Bound (inward 1 1) (P-Q) (-(n:ℤ))

namespace Close

theorem trans (h : Close n P Q) (g : Close n Q R) : Close n P R := by
  unfold Close at *
  simpa using h.add g

theorem plus (h : Close n P Q) (g : Close n R B) : Close n (P+R) (Q+B) := by
  unfold Close at *
  rw [show P+R-(Q+B) = P-Q+(R-B) by ring]
  exact h.add g

theorem times (h : Close n P Q) (R : Plane K) : Close n (P*R) (Q*R) := by
  unfold Close at *
  rw [← sub_mul]
  exact (h.mul (nonpos R 1 1)).mono (by omega)

theorem prod (h : Close n P Q) (g : Close n R B) : Close n (P*R) (Q*B) :=
  (h.times R).trans (by rw [mul_comm Q R,mul_comm Q B]; exact g.times Q)

theorem factor (hn : n ≤ t) (hd : x K ^ t ∣ P-Q) : Close n P Q := by
  obtain ⟨H,hh⟩ := hd
  unfold Close
  rw [hh]
  exact ((((bound_x _ _).pow t).mul (nonpos H 1 1))).mono (by simp; omega)

theorem read (h : Close n P Q) (hl : i+j < n) : entry P i j = entry Q i j := by
  rw [← sub_eq_zero,← entry_sub]
  by_contra hn
  have := h _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at this
  omega

end Close

theorem flat_one (K : Type*) [Field K] (w : Weight) : Bound w (1 : Plane K) 0 := by
  simpa using bound_C w (1 : K)

theorem small_origin (h : entry P 0 0 = 0) : Bound (inward 1 1) P (-1) := by
  intro d hd
  rw [wt_inward,one_mul,one_mul]
  by_contra! he
  have hh : d = idx 0 0 := exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
  rw [hh] at hd
  exact MvPolynomial.mem_support_iff.mp hd h

theorem accum (he : e ≤ 0) (h : Bound w (P-1) e) (hu : entry P 0 0 = 1)
    (n : ℕ) : ∃ Q, Close n (P*Q) 1 ∧ Bound w (Q-1) e := by
  have hv : Bound (inward 1 1) (P-1) (-1) := small_origin (by
    rw [entry_sub,hu,entry,← border_coeff,map_one]
    simp)
  induction n with
  | zero =>
    refine ⟨1,?_,by rw [sub_self]; exact bound_zero _ _⟩
    unfold Close
    simpa using nonpos (P-1) 1 1
  | succ n ih =>
    obtain ⟨Q,hQ,hb⟩ := ih
    have hq : Bound w Q 0 := by
      simpa using (hb.mono he).add (flat_one K w)
    refine ⟨1-(P-1)*Q,?_,?_⟩
    · unfold Close at *
      rw [show P*(1-(P-1)*Q)-1 = 0-(P-1)*(P*Q-1) by ring]
      exact (bound_zero _ _).sub ((hv.mul hQ).mono (by omega))
    rw [show 1-(P-1)*Q-1 = 0-(P-1)*Q by ring]
    exact (bound_zero _ _).sub ((h.mul hq).mono (by omega))

end J2.Orbit360
