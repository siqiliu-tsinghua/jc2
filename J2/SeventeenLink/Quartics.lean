module

public import J2.SeventeenLink.Contact

/-! # The residual variance is a quartic with prescribed low coefficients -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}
variable {Z Y : K[X]}

namespace Inside
variable (h : Inside P F S Z z d n)
include h

theorem reduced_degree_le (hy : coeffX P 2 = X^28*((X^2-1)^2*Y))
    (hd : (24*border P*coeffX P 2-11*(coeffX P 1)^2).natDegree ≤ 74+k) :
    (reduced Z Y).natDegree ≤ k := by
  have he : 24*border P*coeffX P 2-11*(coeffX P 1)^2 =
      X^62*(X^2-1)^6*reduced Z Y := by
    rw [hy,h.first,h.factor,reduced]
    ring
  by_cases hz : reduced Z Y = 0
  · simp [hz]
  have ht : (X^2-1:K[X]).natDegree = 2 := by
    rw [← map_one (C : K →+* K[X]),natDegree_X_pow_sub_C]
  have hn : (X^2-1:K[X]) ≠ 0 := by intro hh; rw [hh,natDegree_zero] at ht; contradiction
  have hv := pow_ne_zero 62 (X_ne_zero (R := K))
  have hw := pow_ne_zero 6 hn
  rw [he,natDegree_mul (mul_ne_zero hv hw) hz,natDegree_mul hv hw,
    natDegree_X_pow,natDegree_pow,ht] at hd
  omega

theorem reduced_degree (hy : coeffX P 2 = X^28*((X^2-1)^2*Y))
    (hd : (24*border P*coeffX P 2-11*(coeffX P 1)^2).natDegree ≤ 78) :
    (reduced Z Y).natDegree ≤ 4 := h.reduced_degree_le hy hd

variable [CharZero K]

theorem reduced_low (hy : coeffX P 2 = X^28*((X^2-1)^2*Y)) :
    (reduced Z Y).coeff 0 = 24*F.coeff 2-11*(F.coeff 1)^2 ∧
    (reduced Z Y).coeff 1 = 0 ∧
    (reduced Z Y).coeff 2 = -4*z*F.coeff 1+55*F.coeff 1^2/4-30*F.coeff 2 := by
  have ha := h.low
  have hb := h.middle
  have hc := h.second
  rw [← coeffX_coeff,hy,square_row] at ha hb hc
  norm_num [coeff_X_pow_mul',coeff_ofNat_mul] at ha hb hc
  rw [ha] at hc
  obtain ⟨h₀,h₁,h₂⟩ := h.initial
  norm_num [reduced,sq,coeff_ofNat_mul,Seventeen.convolution,Finset.sum_range_succ,h₀,h₁,h₂,ha,hb]
  linear_combination 24*hc

end Inside

theorem evaluate_four (hh : f.natDegree ≤ 4) (h₁ : f.coeff 1 = 0) :
    f.eval 1 = (f.coeff 0+f.coeff 2+f.coeff 4)+f.coeff 3 ∧
    f.eval (-1) = (f.coeff 0+f.coeff 2+f.coeff 4)-f.coeff 3 ∧
    (derivative f).eval 1 = (2*f.coeff 2+4*f.coeff 4)+3*f.coeff 3 ∧
    (derivative f).eval (-1) = -((2*f.coeff 2+4*f.coeff 4)-3*f.coeff 3) := by
  have he := f.as_sum_range_C_mul_X_pow' (n := 5) (by omega)
  norm_num [Finset.sum_range_succ,h₁] at he
  generalize f.coeff 0 = a, f.coeff 2 = b, f.coeff 3 = c, f.coeff 4 = d
    at he ⊢
  rw [he]
  norm_num [derivative_mul,derivative_pow,map_ofNat]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

variable [CharZero K]

theorem Inside.incompatible [IsAlgClosed K] (h : Inside P F S Z z d)
    (hv : (24*border P*coeffX P 2-11*(coeffX P 1)^2).natDegree ≤ 78)
    (hl : 12*d = 21*Z.coeff 2+4*Z.coeff 4)
    (h₁ : Contact (coeffX P 2) Z 1) (h₂ : Contact (coeffX P 2) Z (-1)) : False := by
  obtain ⟨Y,hy⟩ := contact_factor h.deep h₁ h₂
  obtain ⟨h₀,he,hq⟩ := h.reduced_low hy
  obtain ⟨e₁,e₂,e₃,e₄⟩ := evaluate_four (h.reduced_degree hy hv) he
  obtain ⟨a₁,a₂,a₃,a₄⟩ := evaluate_four h.degree h.zero
  obtain ⟨hpos,kpos⟩ := h₁.reduced_values (by simp) hy
  obtain ⟨hneg,kneg⟩ := h₂.reduced_values (by simp) hy
  rw [e₁,a₁] at hpos
  rw [e₂,a₂] at hneg
  rw [e₃,a₁,a₃] at kpos
  rw [e₄,a₂,a₄] at kneg
  obtain ⟨_,_,_,_,site⟩ := h.site
  refine scalar_test (tests site.term site.jet.jet) h.sixth h.seventh h.anchor h.correct h.base h.move hl h₀ hq rfl rfl ?_
  apply interpolation (b := Z.coeff 3) (r := (reduced Z Y).coeff 3) (s := (reduced Z Y).coeff 4)
  · linear_combination hpos
  · linear_combination hneg
  · linear_combination kpos
  · linear_combination -kneg

theorem Gap.exclude [IsAlgClosed K] (h : Gap 27 1 21 27 3 U V P Q)
    (g : Seventeen.Marked 21 P Q f J)
    (hr : f.rootMultiplicity 1 = 2) (hw : (border U).rootMultiplicity 1 = 12) : False := by
  obtain ⟨M,he,ht⟩ := h.outer hw
  obtain ⟨F,S,Z,z,hz⟩ := h.inside g hr hw he ht
  have hh := h.conic_degree he ht
  exact hz.incompatible (h.variance_degree he ht)
    (hz.relation (by decide) (M.coeff 1) (by rwa [neg_neg]))
    (h.contact g hz (by simp)) (h.contact g hz (by simp))

end J2.SeventeenLink
