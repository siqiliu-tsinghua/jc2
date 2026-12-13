module

public import J2.Residue.Horizontal
public import J2.Cover.Orbit
public import J2.GD.Orders

/-! # A single heavy centre bounds decay at infinity -/

@[expose] public section
noncomputable section
namespace J2.Horizontal
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q T R : Plane K} {B : Polynomial K}
  {r s A b M k : ℕ}

/-- A horizontal centre whose complement has mass at most the height is
the only point capable of contributing a pole. -/
theorem only_center (h : Horizontal P Q T r s A b) (hc : Centered P Q r s A b M)
    (hm : A ≤ M+b) : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ b := by
  have hb := h.bottom 0
  simp only [translateX,map_zero,add_zero,subst_id] at hb
  have h₀ : (row T).rootMultiplicity 0 = M := by
    apply Nat.mul_left_cancel h.data.left_pos
    exact_mod_cast neg_injective (hb.unique hc.lower)
  intro t ht
  have hh := Cover.two_orders h.ne ht
  rw [h.degree,h₀] at hh
  omega

/-- With only one heavy centre a pole bound gives an upper bound on the
decay at infinity, also in the equality case. -/
theorem single_pole [IsAlgClosed K] (h : Horizontal P Q T r s A b)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ b)
    (hr : Fraction P Q (r*b) B R) (ha : B ≠ 0) (hn : slice R (r*b-1) ≠ 0)
    (hk : (B*slice P (r*b)).rootMultiplicity 0 ≤ (slice R (r*b-1)).rootMultiplicity 0+k) :
    (B*slice P (r*b)).natDegree ≤ (slice R (r*b-1)).natDegree+k := by
  obtain ⟨hp,_,ho⟩ := h.top_orders
  have hd := mul_ne_zero ha hp
  have hx : (X:Polynomial K)^k ≠ 0 := pow_ne_zero _ X_ne_zero
  have ht : B*slice P (r*b) ∣ slice R (r*b-1)*X^k := by
    apply GD.dvd_of_orders hd
    intro t
    rw [rootMultiplicity_mul (mul_ne_zero hn hx)]
    by_cases he : t = 0
    · rw [he,order_pow X_ne_zero,simple_order (f := (X:Polynomial K)) (by simp) (by simp),mul_one]
      exact hk
    obtain ⟨_,_,hj⟩ := h.minimal.keller
    obtain ⟨_,hc⟩ := h.clock
    have hh := hc.no_resonance t
    rw [one_mul] at hh
    have hb := hs t he
    rw [rootMultiplicity_mul hd]
    exact (hr.finite (h.minimal.horizontal h.left).bound hj hp hn (by
      rw [ho]; exact Nat.mul_lt_mul_of_pos_left (by omega) h.data.left_pos)).trans
        (Nat.le_add_right _ _)
  simpa only [natDegree_mul hn hx,natDegree_X_pow] using
    natDegree_le_of_dvd ht (mul_ne_zero hn hx)

end J2.Horizontal
