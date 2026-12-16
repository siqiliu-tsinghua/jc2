module

public import J2.SevenNine.Turn

/-! # The common quadratic lifted from the two disjoint light roots -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open MvPolynomial Residue Light

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

theorem slices (u : Polynomial K) :
    slice (sqY u^7) 13 = 0 ∧ slice (sqY u^7) 12 = 7*u := by
  have he : sqY u^7 = y K^14+along (7*u)*y K^12+along (21*u^2)*y K^10+
      along (35*u^3)*y K^8+along (35*u^4)*y K^6+along (21*u^5)*y K^4+
      along (7*u^6)*y K^2+along (u^7) := by
    simp only [sqY,map_mul,map_pow,map_ofNat]; ring
  simp only [he,slice_add,slice_along_term,slice_along,slice_y_pow]
  simp

theorem slice_degree (h : Tight δ 7 P) : (slice P 12).natDegree ≤ 6 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [slice_coeff]
  by_contra hn
  have := h.upper _ (mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at this
  omega

variable [CharZero K]

open Polynomial in
theorem Tight.symm (h : Tight δ 7 P) (hm : MonicY P 14) (hc : slice P 13 = 0) :
    δ.v.z+δ.w.z = 0 := by
  have hn : (border P).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by rw [hm.border_degree]; decide),
      hm.border_degree,show 14-1 = 13 from rfl,← slice_border,hc,Polynomial.eval_zero]
  have hv := monic_X_sub_C δ.v.z
  have hw := monic_X_sub_C δ.w.z
  rw [(h.good.roots hm).2.2,(hv.pow 7).nextCoeff_mul (hw.pow 7),
    hv.nextCoeff_pow,hw.nextCoeff_pow,nextCoeff_X_sub_C,nextCoeff_X_sub_C,
    nsmul_eq_mul,nsmul_eq_mul] at hn
  push_cast at hn
  linear_combination -hn / 7

open Polynomial in
theorem Tight.quad (h : Tight δ 7 P) (hm : MonicY P 14) (hc : slice P 13 = 0) :
    ∃ u : Polynomial K, u.natDegree ≤ 6 ∧ u.eval 0 ≠ 0 ∧
      Low (P-sqY u^7) 12 ∧ border P = (border (sqY u))^7 := by
  have hz := h.symm hm hc
  have hb : border P = (Polynomial.X^2+Polynomial.C (δ.v.z*δ.w.z))^7 := by
    rw [(h.good.roots hm).2.2,← mul_pow,map_mul]
    congr 1
    have he := congrArg (Polynomial.C : K →+* Polynomial K) hz
    rw [map_add,map_zero] at he
    linear_combination -Polynomial.X*he
  let u := Polynomial.C (7:K)⁻¹*slice P 12
  have hu : 7*u = slice P 12 := by
    unfold u
    rw [← mul_assoc,← map_ofNat (Polynomial.C : K →+* Polynomial K),← map_mul,
      mul_inv_cancel₀ (by norm_num),map_one,one_mul]
  have hl : Low (P-sqY u^7) 12 := by
    have h₁ := (hm.sub ((sqY_monic u).pow 7)).drop_slice (m := 13)
      (by rw [slice_sub,hc,(slices u).1,sub_self])
    exact h₁.drop_slice (m := 12) (by rw [slice_sub,(slices u).2,hu,sub_self])
  have hu₀ : u.eval 0 = δ.v.z*δ.w.z := by
    let f := Polynomial.C (δ.v.z*δ.w.z)
    have hv := slice_border (sqY f^7) 12
    rw [map_pow,sqY,map_add,map_pow,border_y,border_along,show f.eval 0 = _ from
      Polynomial.eval_C,← hb,← slice_border,← hu] at hv
    rw [show y K^2+along f = sqY f from rfl,(slices f).2,Polynomial.eval_mul,
      Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_C] at hv
    exact (mul_left_cancel₀ (by norm_num : (7:K) ≠ 0) hv).symm
  refine ⟨u,?_,?_,hl,by rw [hb,sqY,map_add,map_pow,border_y,border_along,hu₀]⟩
  · exact (natDegree_mul_le.trans (by simpa using
      (slice_degree h)))
  · rw [hu₀,mul_ne_zero_iff]
    exact ⟨fun he => δ.ne (by rw [he,zero_add] at hz; rw [hz,he]),
      fun he => δ.ne (by rw [he,add_zero] at hz; rw [hz,he])⟩

theorem Tight.square [IsAlgClosed K] (h : Tight δ 7 P) (hm : MonicY P 14)
    (hc : slice P 13 = 0) :
    ∃ u : Polynomial K, u.natDegree ≤ 6 ∧ u.eval 0 ≠ 0 ∧
      Light.Good δ 1 (sqY u) ∧ Low (P-sqY u^7) 12 := by
  obtain ⟨u,hd,hn,hl,hb⟩ := h.quad hm hc
  obtain ⟨hv,hw,_⟩ := h.good.roots hm
  refine ⟨u,hd,hn,⟨?_,h.both.lift (by decide) (by decide) hv hw hb hl⟩,hl⟩
  exact (((bound_y K (dir 2 7)).pow 2).mono (by decide)).add
    ((along_upper u).mono (by omega))

open Polynomial in
theorem Tight.short [IsAlgClosed K] (h : Tight δ 7 P) (hm : MonicY P 14)
    (hc : slice P 13 = 0) :
    ∃ u : Polynomial K, u.natDegree ≤ 5 ∧ u.eval 0 ≠ 0 ∧ Light.Good δ 1 (sqY u) := by
  obtain ⟨u,hd,hn,hs,_⟩ := h.square hm hc
  let v := u-Polynomial.C (u.coeff 6)*Polynomial.X^6
  have hv : v.natDegree ≤ 5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    unfold v
    rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow]
    split
    · subst j; exact sub_self _
    rw [coeff_eq_zero_of_natDegree_lt (by omega),sub_zero]
  refine ⟨v,hv,by simpa [v],((bound_y K _).pow 2).mono (by decide) |>.add
    ((along_upper v).mono (by omega)),?_⟩
  have he : sqY v = sqY u - x K^6*MvPolynomial.C (u.coeff 6) := by
    simp only [sqY,v,map_sub,map_mul,map_pow,along_C,along_X]; ring
  rw [he]
  apply hs.both.sub
  have ha (v : Probe K) : Deep 6 6 (v.app (x K^6*MvPolynomial.C (u.coeff 6))) := by
    rw [map_mul,map_pow,Probe.app,subst_x]
    exact (((x_deep (K := K) 6).dvd (dvd_mul_right _ v.I)).pow 6).dvd (dvd_mul_right _ _)
  exact ⟨ha _,ha _⟩

end J2.SevenNine
