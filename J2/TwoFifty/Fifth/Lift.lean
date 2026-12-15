module

public import J2.TwoFifty.Fifth.Width
public import J2.Approx.DoubleWidth

/-! # Two lifts of the same monic root on the overlap -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q : Plane K} {J z : K} {n : ℕ} {γ : ℤ}

def precision (n : ℕ) := (24*n+28)/5

variable [CharZero K] [IsAlgClosed K]

theorem Frame.lift (h : Frame P Q z J) (hq : Level (dir 1 γ) Q 50)
    (hg : 0 ≤ γ) (hn : 0 < n) :
    ∃ S, border S = X^(4*n+4)*(X+C z)^n ∧ Level (dir 1 γ) S (5*n+4) ∧
      Fold.Lower (4*n+4) S ∧ x K^(precision n) ∣ y K^40*Q^n-S^10 := by
  have hp := Approx.fold_starts (e := 10) h.q h.zn
  have hj : localJac 50 20 (center (-z) Q) (center (-z) P) = x K^66*MvPolynomial.C (-J) := by
    rw [center,localJac_subst_y,h.toPair.swapped]
    simp [x,y,mul_comm]
  obtain ⟨U,path,hs,hb⟩ := GD.unit_until (E := 50) (F := 20) (c := 4) hp
    (by decide) (by decide) hj (by simpa using h.jn) (by decide : 48 ≤ 50) (by decide +kernel)
  rw [show 5*n+4 = 4*n+4+n by omega]
  apply Approx.fold_bounded (e := 10) hg (by decide) h.zn hn rfl h.q hq h.high path hs hb
  all_goals unfold precision; omega

theorem Pair.backward (h : Pair P Q z J) (hq : Level (dir 1 2) Q 50)
    (hh : ¬∃ b, PureRow (dir 1 2) Q 50 b) (hn : 0 < n) (he : 2 ∣ n) :
    ∃ T, MonicY T (5*n) ∧ Level (dir 1 2) T (5*n) ∧
      x K^(5*n+2) ∣ (invert 2 50 Q)^n-T^10 := by
  refine Approx.reverse_lift (e := 10) (k := 25) (by decide) hn rfl (by omega) hq
    (Approx.monic_level hq (by decide) h.monic h.degree) ?_ (fun _ hs => h.width hq hs)
  intro t ht
  rw [show border (invert 2 50 Q) = faceCol (dir 1 2) (50*dir 1 2 1) Q from
    hq.border_reindex _] at ht ⊢
  exact h.half (by decide) (by decide) hq hh t ht

end J2.TwoFifty.Fifth
