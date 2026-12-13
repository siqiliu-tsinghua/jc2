module

public import J2.Sixfold.Quad.Force

/-! # Incompatible linear coefficient for the split into two triples -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Quad
open Polynomial Twisted

variable {K : Type*} [Field K] [CharZero K] {b c d m : Polynomial K} {A B D : K}

set_option maxHeartbeats 520000 in
theorem Rows.zeros (h : Rows b c d m A B D) :
    c.coeff 0 = 0 ∧ d.coeff 1 = 0 ∧ b.coeff 1 = 0 := by
  obtain ⟨v,hv,hf⟩ := W_solve h.an h.top
  have hn : c*d ≠ 0 := by rw [hf]; exact mul_ne_zero (C_ne_zero.mpr hv) seven_ne
  obtain ⟨hc,hd⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨k,hk⟩ := h.remainder
  obtain ⟨hc',hd',hb'⟩ := degrees hc hd (by rw [hf,natDegree_C_mul hv,seven_deg])
    (Quad.low_degree hk) h.low_degree
  let x := c.leadingCoeff⁻¹
  let y := c.leadingCoeff/v
  let z := y^2/x^2
  have hl := leadingCoeff_ne_zero.mpr hc
  have hx : x ≠ 0 := inv_ne_zero hl
  have hy : y ≠ 0 := div_ne_zero hl hv
  have hz : z ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hx)
  have hm : (C x*c).Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hl)
  have he : (C x*c)*(C y*d) = seven K := by
    rw [mul_mul_mul_comm,← map_mul,hf,← mul_assoc,← map_mul,
      show x*y*v = 1 by unfold x y; field_simp,map_one,one_mul]
  have hh : (C z*b*(C x*c)^2-(C y*d)^2-C (y^2*k)*(quad K)^4).natDegree ≤ 3 := by
    have hi : C z*C x^2 = C y^2 := by
      rw [← map_pow,← map_mul,show z*x^2 = y^2 from div_mul_cancel₀ _ (pow_ne_zero _ hx),map_pow]
    suffices C z*b*(C x*c)^2-(C y*d)^2-C (y^2*k)*(quad K)^4 =
        C (y^2)*(b*c^2-d^2-C k*(quad K)^4) by
      rw [this]; exact (natDegree_C_mul_le _ _).trans hk
    rw [map_mul,map_pow]
    linear_combination b*c^2*hi
  obtain ⟨_,h₀,_,h₁,h₂⟩ := forced (by rw [natDegree_C_mul hx,hc'])
    (by rw [natDegree_C_mul hy,hd']) ((natDegree_C_mul_le _ _).trans hb') hm he hh
  simpa [coeff_C_mul,hx,hy,hz] using And.intro h₀ (And.intro h₁ h₂)

omit [CharZero K] in
theorem at_zero {p : Polynomial K} (hp : p.coeff 1 = 0) : (derivative p).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero,coeff_derivative,zero_add,hp,zero_mul]

theorem Rows.impossible (h : Rows b c d m A B D) : False := by
  obtain ⟨hc,hd,hb⟩ := h.zeros
  rw [coeff_zero_eq_eval_zero] at hc
  have hn := congrArg (eval 0) h.next
  norm_num [W,quad,derivative_mul,derivative_pow,map_ofNat,eval_ofNat,hc,at_zero hd,h.an] at hn
  have he := congrArg (fun p : Polynomial K => (derivative p).eval 0) h.low
  have he₀ : (W 1 1 b).eval 0 = 0 := by simp [W,quad,derivative_pow,at_zero hb]
  norm_num [J₀,quad,derivative_mul,derivative_pow,map_ofNat,eval_ofNat,hc,he₀,hn,h.bn] at he

theorem exclude {P Q : Plane K} (g : Raw P Q 2 (quad K)) : False := by
  obtain ⟨S,T,L,m,A,B,D,h⟩ := g.small simple_quad (by decide)
  exact (rows h).impossible

end J2.Sixfold.Quad
