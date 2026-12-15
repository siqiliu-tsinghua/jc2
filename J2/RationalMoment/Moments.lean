module

public import J2.RationalMoment.Combine
public import J2.TwoFiftyFive.Fifteen

/-! # Four double-root and two triple-root moments with a second finite point -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z : K} {w : Weight}
    {k l i j m n : ℕ} {L : ℤ}

/-- Triple roots can first contribute at index six, double roots at
seven. Simple roots contribute at neither index. -/
theorem Face.five_delay {B : Plane K} (h : Face 2 3 5 4 m P Q f J) (hm : 0 < m)
    (ht : (i = 6 ∧ ∀ t, f.rootMultiplicity t ≤ 3) ∨
      (i = 7 ∧ ∀ t, f.rootMultiplicity t ≤ 2))
    (hw : Piece P (G*Q) B R (2*m) 128) : X^i ∣ slice R (2*m-1) := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hi : i ≤ 7 := by rcases ht with h|h <;> omega
  have hv : AtIndex P (G*Q) (2*m) 128 j ((slice R (2*m-1)).coeff j) :=
    ⟨_,_,hw,(slice_coeff R j (2*m-1)).symm⟩
  obtain ⟨w,he,hw⟩ := hv.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) hm (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun t hm => ?_
  have hp := (GD.root_mem h.monic.ne_zero).mp hm
  have hv := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  by_cases e : f.rootMultiplicity t = 1
  · rw [e] at hv
    exact h.five_early (by omega) hv
  by_cases e' : f.rootMultiplicity t = 2
  · rw [e'] at hv
    exact weight_early (h.chart e' (by decide)) (a := 7) (b := 3)
      (by decide +kernel) (by decide) rfl (by omega) (by decide) hv
  obtain ⟨h₁,h₂⟩ := ht.resolve_right (fun h₀ => by have := h₀.2 t; omega)
  have h₃ : f.rootMultiplicity t = 3 := by have := h₂ t; omega
  rw [h₃] at hv
  exact weight_early (h.chart h₃ (by decide)) (a := 3) (b := 2)
    (by decide +kernel) (by decide) rfl (by omega) (by decide) hv

namespace OuterFifteen

theorem early {B : Plane K} (h : Face 2 3 5 4 15 P Q f J)
    (ht : (i = 6 ∧ ∀ t, f.rootMultiplicity t ≤ 3) ∨
      (i = 7 ∧ ∀ t, f.rootMultiplicity t ≤ 2))
    (hw : Piece P (G*Q) B R 30 128) : X^i ∣ slice R 29 :=
  h.five_delay (by decide) ht hw

theorem two (h : OuterFifteen P Q f J) (hz : LightPoint P Q z)
    (hp : CornerBound (dir 1 l) P 10 30) (hl : 1 ≤ l)
    (ht : ∀ z, f.rootMultiplicity z ≤ 2) : PowerMoments f 2 3 4 := by
  apply TwoFiftyFive.fifteen_two_of_tests h.toFace ht
  intro j hj
  exact h.tests hz hp hl (by decide) (fun g => early h.toFace (.inr ⟨rfl,ht⟩) g)
    (by omega) (by omega)

theorem three (h : OuterFifteen P Q f J) (hz : LightPoint P Q z)
    (hp : CornerBound (dir 1 l) P 10 30) (hl : 1 ≤ l)
    (ht : ∀ z, f.rootMultiplicity z ≤ 3) : PowerMoments f 3 7 2 := by
  apply TwoFiftyFive.fifteen_three_of_tests h.toFace ht
  intro j hj
  exact h.tests hz hp hl (by decide) (fun g => early h.toFace (.inl ⟨rfl,ht⟩) g)
    (by omega) (by omega)

end OuterFifteen

end J2.Poles
