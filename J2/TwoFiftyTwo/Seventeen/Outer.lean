module

public import J2.TwoFiftyTwo.Seventeen.Input
public import J2.Moment.LinearCutoff
public import J2.Moment.Prefix
public import J2.Poles.BoxMoment
public import J2.Cover.Orbit

/-! # The fourth moment has at most one simple finite pole -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial Poles Residue Moment

variable {K : Type*} [Field K] {P Q : Plane K} {f : K[X]} {J : K}

namespace Seventeens
variable {m : ℕ} (h : Seventeens P Q f J m)
include h

theorem origin : (slice P (2*m)).eval 0 = 1 := by simpa using h.power_top 1

theorem location :
    ∃ z : K, ∀ w : K, ∀ r : ℕ, 0 < r → (border (Moment.turn 12 (2*m) P)).rootMultiplicity w = r →
      r = 6 ∨ (r = 12 ∧ w = z ∧ w ≠ 0) := by
  have hn : slice P (2*m) ≠ 0 := fun he => one_ne_zero (by rw [← h.origin,he,eval_zero])
  have ht : (slice P (2*m)).reverse.natDegree ≤ 12 :=
    (reverse_natDegree_le _).trans_eq h.full
  have h₀ : ∃ z : K, ∀ w : K, (slice P (2*m)).reverse.rootMultiplicity w = 12 → w = z := by
    by_cases he : ∃ z, (slice P (2*m)).reverse.rootMultiplicity z = 12
    · obtain ⟨z,hz⟩ := he
      refine ⟨z,fun w hw => ?_⟩
      by_contra hne
      have := Cover.two_orders (mt reverse_eq_zero.mp hn) hne
      omega
    exact ⟨0,fun w hw => (he ⟨w,hw⟩).elim⟩
  obtain ⟨z,hz⟩ := h₀
  refine ⟨z,?_⟩
  intro w r hr hw
  rw [h.hp.border_reverse h.full] at hw
  have hn' : w ≠ 0 := by
    rintro rfl
    have he : ¬(slice P (2*m)).reverse.IsRoot 0 := by
      rw [IsRoot,← coeff_zero_eq_eval_zero,coeff_zero_reverse]
      exact leadingCoeff_ne_zero.mpr hn
    rw [rootMultiplicity_eq_zero he] at hw
    omega
  have h₁ := h.step w⁻¹ (inv_ne_zero hn')
  rw [← order_reverse _ (inv_ne_zero hn'),inv_inv,hw] at h₁
  have h₂ := (order_le_degree (slice P (2*m)).reverse w).trans ht
  by_cases hs : r = 6
  · exact Or.inl hs
  have he : r = 12 := by omega
  exact Or.inr ⟨he,hz w (hw.trans he),hn'⟩

variable [CharZero K] [IsAlgClosed K]

theorem fourth (hl : GD.lightTestBefore (2*m) 1 12 (12*2) = false) :
    ∃ (z : K) (W : Polynomial K), Mark P (Moment.linear z*(y K^4*Q)) (2*m) W ∧ W.natDegree ≤ 7 := by
  have hb := h.size
  have hj : Order (Moment.turn 12 (2*m) P) (Moment.turn 18 (3*m) Q) (2*m) (3*m) 1 := by
    refine ⟨MvPolynomial.C (-J)*y K^1,?_⟩
    rw [h.hp.turn_eqn h.hq h.equation (j := 1) (by decide)]
    ring
  have hs : Power (Moment.turn 12 (2*m) P) (Moment.turn 18 (3*m) Q) (2*m) (3*m) 1 := by simpa using hj.power 1
  obtain ⟨z,hz⟩ := h.location
  refine ⟨z,h.hp.linear_moment h.hq h.origin (by decide) (by omega) rfl (by omega)
    hs.as_ratio ?_⟩
  intro w r hr hw
  rcases hz w r hr hw with rfl|⟨rfl,rfl,hn⟩
  · left; omega
  right
  exact ⟨rfl,2,1,by decide,by decide,by omega,
    h.hp.depth_two h.hq h.equation h.jn (j := 1) (by decide) h.origin (by decide)
      (by omega) hn hw hl,by omega⟩

end Seventeens

end J2.TwoFiftyTwo
