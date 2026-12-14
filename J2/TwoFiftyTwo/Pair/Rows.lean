module

public import J2.TwoFiftyTwo.Pair.Clear
public import J2.Moment.Paired
public import J2.Moment.Reflection

/-! # The fourth row vanishes and the fifth row is constant -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial Poles Residue TwoThirtyOne TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q Z R : Plane K} {f u : Polynomial K} {J z ε : K}

omit [IsAlgClosed K] in
theorem Bounded.ratio (h : Bounded P Q f J) :
    Moment.Ratio (Moment.turn 18 54 (P^3)) (Moment.turn 21 69 (quad K^3*Q)) 54 63 1 := by
  have h₀ : Moment.Order (Moment.turn 6 18 P) (Moment.turn 21 63 Q) 18 63 1 := by
    refine ⟨MvPolynomial.C (-J)*y K^1,?_⟩
    rw [h.hp.turn_eqn h.hq h.equation (j := 1) (by decide)]
    ring
  have h₁ : Moment.Power (Moment.turn 6 18 P) (Moment.turn 21 63 Q) 18 63 1 := by simpa using h₀.power 1
  change Moment.Ratio (Moment.turn (3*6) (3*18) (P^3))
    (Moment.turn (3*0+21) (3*2+63) (quad K^3*Q)) 54 63 1
  rw [h.hp.turn_pow (by decide : 0 < 3),(quad_box.pow 3).turn_mul h.hq]
  exact (h₁.denominator (by decide : 0 < 3)).multiply _

theorem Bounded.rows (h : Bounded P Q f J) (hZ : Moment.Box Z 5 15)
    (hd : x K^6 ∣ quad K^3*Q-P^3*Z) :
    coeffX Z 4 = 0 ∧ (coeffX Z 5).natDegree ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := (h.hp.pow 3).read_pair ((quad_box.pow 3).mul h.hq) hZ (by decide) rfl rfl hd
  have ht := (h.hp.pow 3).turn_top (h.power_top 3)
  have hv : X^12 ∣ slice (Moment.turn 5 15 Z) 1 := X_pow_dvd_iff.mpr fun i hi =>
    h₁.zero_ratio (by decide) ht h.ratio (by decide) (by omega)
  have he : coeffX Z 4 = 0 := by
    by_contra hn
    have hl := natDegree_le_of_dvd (h.divides hZ hd) hn
    rw [natDegree_pow,span_degree] at hl
    have hu := hZ.degree (by decide : 4 ≤ 5) hv
    omega
  have hv' : X^15 ∣ slice (Moment.turn 5 15 Z) 0 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    refine h₁.double_order h₂ (by decide) ht h.ratio (by decide) (by omega) ?_
    intro j _
    change (slice (Moment.turn 5 15 Z) (5-4)).coeff j = 0
    rw [hZ.reflection (by decide : 4 ≤ 5),he,coeff_reflect,coeff_zero]
  exact ⟨he,hZ.degree (by decide : 5 ≤ 5) hv'⟩

theorem Bounded.impossible (h : Bounded P Q f J) : False := by
  obtain ⟨B,w,b⟩ := Moment.model (h.hp.pow 3).right (h.power_top 3) 500
  obtain ⟨Z,hZ,hd⟩ := h.clear b
  have ht := (h.rows hZ hd).2
  have hw : quad K*(weight (0:K) 0*Q) = quad K^3*Q := by
    simp only [weight,map_zero,zero_mul,sub_zero,add_zero]
    ring
  obtain ⟨U,L,S,hs,hu,hc,he⟩ := b.proper_piece (Q := weight (0:K) 0*Q) (Z := Z)
    (by decide) (k := 1) quad_monic (by rw [hw]; exact h.quiet b)
    (by rw [hw]; exact hd) (by decide : 5 < 6) (by decide)
  have hdv : span K ∣ coeffX Z 5-U := by
    rw [he,coeffX_sub,sub_sub_cancel,quad_eq,coeffX_vertical_mul]
    exact dvd_mul_right _ _
  have hr : coeffX Z 5 = U := by
    apply sub_eq_zero.mp
    by_contra hn
    have hl := (natDegree_le_of_dvd hdv hn).trans (natDegree_sub_le ..)
    rw [span_degree] at hl
    omega
  have hh : entry S 5 53 = 0 :=
    hc.symm.trans (coeff_eq_zero_of_natDegree_lt (by rw [← hr]; omega))
  obtain ⟨v,hv,hu'⟩ := h.opposite hs (b.border_eq (by decide)) (by decide) hh
  exact h.toQuartics.impossible (by decide) hv hu'

end J2.TwoFiftyTwo
