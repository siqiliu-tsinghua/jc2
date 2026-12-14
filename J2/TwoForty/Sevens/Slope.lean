module

public import J2.TwoForty.Sevens.Setup
public import J2.TwoTwentyEight.Input
public import J2.Trace.Mean

/-! # The logarithmic coefficient of the common translation in the reciprocal chart -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Sevens
open Polynomial Poles Residue Moment TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H Z : Plane K}
    {f W M D E U V N : Polynomial K} {J z b : K}

omit [IsAlgClosed K] in
theorem Capped.cubic (h : Capped P Q f J) {p : Polynomial K}
    (hd : Light.Deep 3 24 (translateY p (Moment.turn 8 32 P))) :
    (p^3).coeff 1 = 0 := by
  have hp : Box P 8 32 := ⟨h.leftCap,h.hp⟩
  have hq : Box Q 12 48 := ⟨h.rightCap,h.hq⟩
  have a := Moment.turn_bound 8 32 P
  have b := Moment.turn_bound 12 48 Q
  apply Trace.mean_resonance (n := 79) (J := -J/3) (j := 3) (a := 3)
    _ a.left b.left a.right (hp.turn_top h.top) hd (by decide) (by decide)
    (div_ne_zero (neg_ne_zero.mpr h.jn) (by norm_num)) rfl (by decide)
  rw [hp.turn_eqn hq h.equation (j := 2) (by decide)]
  change MvPolynomial.C (-J)*x K^79*y K^2 = _
  have hj : MvPolynomial.C (σ := Fin 2) (-J/3) * 3 = -MvPolynomial.C J := by
    rw [← map_neg,← map_ofNat MvPolynomial.C (n := 3),← map_mul,div_mul_cancel₀ _ (by norm_num)]
  simp [x,y]
  linear_combination -(x K)^79*(y K)^2*hj

theorem Capped.slope (h : Capped P Q f J) (r : Rows P M D E) (hm : Mother f M)
    (hd : D.natDegree ≤ 6) : D.coeff 6 = 0 ∨ D.coeff 5+(2-M.coeff 1)*D.coeff 6 = 0 := by
  obtain ⟨G,hG⟩ := h.width
  let p := -G
  have hw : Light.Deep 3 24 (translateY p (Moment.turn 8 32 P)) := by
    simpa only [translateY,p,map_neg,Moment.move,moveY,sub_eq_add_neg] using hG
  have hh := h.cubic hw
  have hp : Box P 8 32 := ⟨h.leftCap,h.hp⟩
  have hu := (Light.variance (Moment.turn_bound 8 32 P).right (by decide) (a := 3) hw).1
  have hr := Polynomial.X_pow_dvd_iff.mp hu
  have h₀ := hr 0 (by decide)
  have h₁ := hr 1 (by decide)
  have ht : (span K^12*M).natDegree = 26 := by
    rw [natDegree_mul (pow_ne_zero _ span_monic.ne_zero) hm.monic.ne_zero,natDegree_pow,
      span_degree,hm.degree]
  obtain ⟨t₀,t₁⟩ := top_next ((span_monic.pow _).mul hm.monic) ht (by decide) hd (by decide)
  rw [(span_monic.pow _).nextCoeff_mul hm.monic,span_monic.nextCoeff_pow,span_next,
    nextCoeff_of_natDegree_pos (show 0 < M.natDegree by rw [hm.degree]; decide),hm.degree] at t₁
  have hs := hp.turn_top h.top
  rw [← coeff_zero_eq_eval_zero] at hs
  rw [coeff_add,mul_coeff_zero,coeff_natCast_mul,hs,mul_one,slice_coeff,
    hp.read (show 1+7=8 from rfl) (show 32+0=32 from rfl),← coeffX_coeff,r.first,t₀] at h₀
  rw [coeff_add,mul_coeff_one,coeff_natCast_mul,coeff_natCast_mul,hs,mul_one,slice_coeff,
    hp.read (show 1+7=8 from rfl) (show 31+1=32 from rfl),← coeffX_coeff,r.first,t₁,slice_coeff,
    hp.read (show 0+8=8 from rfl) (show 31+1=32 from rfl),entry,← border_coeff,h.first,hm.next] at h₁
  rw [pow_succ,sq,mul_coeff_one,mul_coeff_zero,mul_coeff_one] at hh
  norm_num at h₀ h₁
  by_cases he : p.coeff 0 = 0
  · left; simpa [he] using h₀
  have hz : p.coeff 1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:K) ≠ 0) (pow_ne_zero 2 he))
    linear_combination hh
  right
  linear_combination h₁-(2*M.coeff 1-14)*h₀-8*hz

end J2.TwoForty.Sevens
