module

public import J2.FourHundred.AxisNormalize

/-! # Matching the two leading coefficients before centering -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {z J v : K}
    {f p q : K[X]} {m n i j N a b : ℕ}

theorem Equation.leads (h : Equation p q) (hp : p.natDegree = 9) (hq : q.natDegree = 15) :
    q.leadingCoeff^3 = p.leadingCoeff^5 := by
  obtain ⟨a,b,c,d,e,f,g,hd⟩ := h
  have he := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 21 < 45))
  iterate 7 rw [coeff_sub_eq_left_of_lt (by compute_degree; all_goals omega)] at he
  rw [coeff_sub,sub_eq_zero] at he
  rw [← coeff_pow_mul_natDegree,← coeff_pow_mul_natDegree,hq,hp]
  exact he

theorem Equation.scale (h : Equation p q) {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : v^3 = u^5) : Equation (C u*p) (C v*q) := by
  obtain ⟨a,b,c,d,e,f,g,hd⟩ := h
  let t (c : K) (i j : ℕ) := v^3*c/(u^i*v^j)
  have ht (c : K) (i j : ℕ) :
      C (t c i j)*((C u*p)^i*(C v*q)^j) = C (v^3)*(C c*(p^i*q^j)) := by
    have h₁ : C (t c i j)*(C u^i*C v^j) = C (v^3)*C c := by
      rw [← map_pow,← map_pow,← map_mul,← map_mul,← map_mul,div_mul_cancel₀ _
        (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv))]
    rw [mul_pow,mul_pow,mul_mul_mul_comm (C u^i),← mul_assoc,h₁]
    ring
  refine ⟨t a 3 1,t b 1 2,t c 4 0,t d 2 1,t e 0 2,t f 3 0,t g 1 1,?_⟩
  have h₁ : (C v*q)^3-(C u*p)^5 = C (v^3)*(q^3-p^5) := by
    rw [mul_pow,mul_pow,← map_pow,← map_pow,he,mul_sub]
  have ha := ht a 3 1
  have hb := ht b 1 2
  have hc := ht c 4 0
  have hd' := ht d 2 1
  have he' := ht e 0 2
  have hf := ht f 3 0
  have hg := ht g 1 1
  simp only [pow_zero,pow_one] at ha hb hc hd' he' hf hg
  rw [h₁,ha,hb,hc,hd',he',hf,hg,← mul_sub,← mul_sub,← mul_sub,← mul_sub,
    ← mul_sub,← mul_sub,← mul_sub]
  exact (natDegree_C_mul_le ..).trans hd

theorem Fiber.normal [CharZero K] (g : Fiber P Q z J p q) :
    ∃ r s : K[X], Normal r s := by
  have h := g.gaps
  have hp := ne_zero_of_natDegree_gt (show 0 < p.natDegree by rw [h.dp]; decide)
  have hq := ne_zero_of_natDegree_gt (show 0 < q.natDegree by rw [h.dq]; decide)
  have ha := inv_ne_zero (leadingCoeff_ne_zero.mpr hp)
  have hb := inv_ne_zero (leadingCoeff_ne_zero.mpr hq)
  have he := g.equation21.leads h.dp h.dq
  have hs := g.equation21.scale ha hb (by rw [inv_pow,inv_pow,he])
  have hm : (C p.leadingCoeff⁻¹*p).Monic := by
    rw [mul_comm]; exact monic_mul_leadingCoeff_inv hp
  have hn : (C q.leadingCoeff⁻¹*q).Monic := by
    rw [mul_comm]; exact monic_mul_leadingCoeff_inv hq
  obtain ⟨t,ht⟩ := depress (by rw [natDegree_C_mul ha,h.dp]) hm
  have hw := h.shift ha hb t
  have hr := shift_regular g.regular ha hb t
  refine ⟨_,_,?_,hm.comp (monic_X_add_C t) (by simp),hn.comp (monic_X_add_C t) (by simp),
    ht,hs.translate t,?_⟩
  · simpa only [mul_comp,C_comp] using hw
  · simpa only [mul_comp,C_comp] using hr

end J2.FourHundred.Axis
