module

public import J2.FourteenPlace.Linear
public import J2.FourteenPlace.Lift

/-! # Reading the two moments of the degree-five quotient -/

@[expose] public section
noncomputable section
namespace J2.FourteenPlace
open Polynomial Residue Fourteen

variable {K : Type*} [Field K] {P Q H Z : Plane K}
    {f g A B W R S : K[X]} {v c J z : K} {i j k n : ℕ}

structure Window (P Q Z : Plane K) (w : ℕ := 26) : Prop where
  box : Moment.Box Z 5 w
  deep : Bound (inward 1 5) Z (-25)
  div : x K^6 ∣ y K^11*Q-P*Z

namespace Window
variable {w : ℕ} (h : Window P Q Z w)
include h

open GD

theorem product (hp : Frame 4 P) (hq : Frame 5 Q) :
    Agree 6 (reflect 15 (border (angular 5 Q)))
      (reflect 12 (border (angular 4 P))*border (lift 25 Z)) ∧
    Agree 6 (reflect 15 (coeffX (angular 5 Q) 1))
      (reflect 12 (border (angular 4 P))*coeffX (lift 25 Z) 1+
       reflect 12 (coeffX (angular 4 P) 1)*border (lift 25 Z)) := by
  have hy : Bound (inward 1 5) (y K^11) (-11) := ((bound_y _ _).pow _).mono (by decide)
  have hv : reindex (inward 1 5) (-11) 0 (y K^11) = 1 := by
    rw [show y K^11 = MvPolynomial.monomial (idx 0 11) 1 by simp [monomial_pair],
      reindex_term]
    norm_num [wt_inward]
  have he : lift 81 (y K^11*Q-P*Z) = lift (14*5) Q-lift (14*4) P*lift 25 Z := by
    rw [map_sub,lift,lift,lift,lift,
      show -(↑(81:ℕ):ℤ) = -11 + -↑(14*5:ℕ) by decide,
      hy.reindex_mul hq.low,hv,one_mul,
      show (-11:ℤ) + -↑(14*5:ℕ) = -↑(14*4:ℕ) + -25 by decide,
      hp.low.reindex_mul h.deep]
    rfl
  have h₀ := low_lift (i := 0) (k := 81) h.div
  have h₁ := low_lift (i := 1) (k := 81) h.div
  simp only [he,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    Nat.sub_zero,Nat.sub_self,lift_frame hp,lift_frame hq] at h₀ h₁
  simp only [coeffX_zero] at h₀ h₁
  exact ⟨h₀,h₁⟩

theorem values [CharZero K] [IsAlgClosed K] (t : Fourteen.Marked P Q f J)
    (hp : Frame 4 P) (hq : Frame 5 Q) :
    (entry Z 4 6 = 0 → entry Z 4 5 = 0) ∧ entry Z 5 1 ≠ 0 := by
  obtain ⟨β,hβ,hf⟩ := t.shape
  have h₁ := t.first.trans (congrArg (· ^ 4) hf)
  have h₂ := t.second.trans (congrArg (· ^ 5) hf)
  obtain ⟨h₀,hl,_⟩ := raw_rows (frame_equation t hp hq)
  have ha : Fourteen.Terminal (border (angular 4 P)) (border (angular 5 Q)) (-J) :=
    ⟨hp.degree h₁ hβ,hq.degree h₂ hβ,by simpa [X_dvd_iff] using hp.vanish (i := 0) (by decide),
      by simpa [X_dvd_iff] using hq.vanish (i := 0) (by decide),neg_ne_zero.mpr t.jn,h₀⟩
  obtain ⟨hr,hs⟩ := h.product hp hq
  have hu := linear ha (X_dvd_iff.mpr (hp.vanish (by decide)))
    (X_dvd_iff.mpr (hq.vanish (by decide))) hl (hp.vertical.horizontal_degree _)
    (hp.first_top h₁ hβ) hr hs
  simp only [coeffX_coeff,border_coeff] at hu
  change (entry (lift 25 Z) 1 4 = 0 → entry (lift 25 Z) 0 4 = 0) ∧
    entry (lift 25 Z) 1 5 ≠ 0 at hu
  rw [lift_entry (k := 25) h.deep (i := 4) (u := 1) (j := 6) rfl,
    lift_entry (k := 25) h.deep (i := 4) (u := 0) (j := 5) rfl,
    lift_entry (k := 25) h.deep (i := 5) (u := 1) (j := 1) rfl] at hu
  exact hu

end Window

end J2.FourteenPlace
