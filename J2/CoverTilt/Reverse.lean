module

public import J2.CoverTilt.Row
public import J2.Univariate.Reverse

/-! # Recovering a single reciprocal root from the orbit polynomial -/

@[expose] public section
noncomputable section
namespace J2.CoverTilt
open Polynomial Residue Poles Moment

variable {K : Type*} [Field K] {P Q U V : Plane K}
  {m n k l v i j : ℕ} {a b z : K} {f g : Polynomial K}

theorem Row.reverse (h : Row v i k U f) (hv : 0 < v) (hd : g.natDegree = i)
    (hf : f = C a*(X^k*expand K v g)) :
    ∃ b, border (Moment.tilt v i k U) = C b*g.reverse := by
  obtain ⟨b,he⟩ := h.edge
  refine ⟨b*a,?_⟩
  ext t
  rw [border_coeff,coeff_C_mul,coeff_reverse,hd]
  change entry _ 0 t = _
  rcases le_or_gt t i with ht|ht
  · rw [revAt_le ht,h.cap.read (Nat.sub_add_cancel ht) (Nat.add_zero _),he,hf,coeff_C_mul,
      add_comm k,coeff_X_pow_mul,mul_comm v,coeff_expand_mul hv,mul_assoc]
  rw [revAt_eq_self_of_lt ht,coeff_eq_zero_of_natDegree_lt (hd.trans_lt ht),mul_zero,
    ← slice_coeff,(tilt_height _ _ _ _).slice_zero (by omega),coeff_zero]

theorem Row.center (h : Row v i k U f) (hv : 0 < v) (hz : z ≠ 0)
    (ht : (border U).coeff k = 1)
    (hf : f = C a*(X^k*expand K v ((X-C z)^i))) :
    border (Residue.center z⁻¹ (Moment.tilt v i k U)) = X^i := by
  obtain ⟨b,he⟩ := h.reverse hv (by rw [natDegree_pow,natDegree_X_sub_C,mul_one]) hf
  have hr : (X-C z).reverse = C (-z)*(X-C z⁻¹) := by
    rw [Polynomial.reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one,
      mul_sub,← map_mul,neg_mul, mul_inv_cancel₀ hz,map_neg,map_neg,map_one]
    ring
  rw [reverse_pow,hr,mul_pow,← mul_assoc,← map_pow,← map_mul] at he
  have h₀ := h.cap.top ht
  have hh : ((X-C z⁻¹)^i).coeff i = 1 := by
    simpa [natDegree_pow] using ((monic_X_sub_C z⁻¹).pow i).coeff_natDegree
  rw [slice_border,he,coeff_C_mul,hh,mul_one] at h₀
  rw [border_center,he,h₀,map_one,one_mul,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]

end J2.CoverTilt
