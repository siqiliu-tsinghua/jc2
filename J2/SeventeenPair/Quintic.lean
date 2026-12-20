module

public import J2.SeventeenLink.Quartics
public import J2.SeventeenPair.Scalar

/-! # The fifth-degree numerator and the two light roots -/

@[expose] public section
noncomputable section
namespace J2.SeventeenPair
open Polynomial Residue Poles SeventeenLink

variable {K : Type*} [Field K] {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D Z Y : K[X]} {m n i j k l : ℕ}

theorem evaluate_five (hh : f.natDegree ≤ 5) (h₁ : f.coeff 1 = 0) :
    f.eval 1 = (f.coeff 0+f.coeff 2+f.coeff 4)+(f.coeff 3+f.coeff 5) ∧
    f.eval (-1) = (f.coeff 0+f.coeff 2+f.coeff 4)-(f.coeff 3+f.coeff 5) ∧
    (derivative f).eval 1 = (2*f.coeff 2+4*f.coeff 4)+(3*f.coeff 3+5*f.coeff 5) ∧
    (derivative f).eval (-1) = -((2*f.coeff 2+4*f.coeff 4)-(3*f.coeff 3+5*f.coeff 5)) := by
  have he := f.as_sum_range_C_mul_X_pow' (n := 6) (by omega)
  norm_num [Finset.sum_range_succ,h₁] at he
  generalize f.coeff 0 = a, f.coeff 2 = b, f.coeff 3 = c, f.coeff 4 = d, f.coeff 5 = e
    at he ⊢
  rw [he]
  norm_num [derivative_mul,derivative_pow,map_ofNat]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- The cubic weight viewed in the inner coordinate. -/
def symbol (a b c d : K) : K[X] := C a*X^3+C b*X^2+C c*X+C d

theorem relation (h : Inside P F S Z z d 5)
    (hd : (X*coeffX P 1+12*symbol a b c d*border P).natDegree ≤ 41) :
    12*d = 21*Z.coeff 2+4*Z.coeff 4 := by
  have hh (i : ℕ) (hi : 41 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  have h₄ := hh 44 (by decide)
  have h₂ := hh 42 (by decide)
  have he : 12*symbol a b c d*border P = X^34*
      (12*(X^8*symbol a b c d-4*(X^6*symbol a b c d)+6*(X^4*symbol a b c d)-
        4*(X^2*symbol a b c d)+symbol a b c d)) := by rw [h.first]; ring
  rw [he,coeff_add,coeff_X_mul,coeffX_coeff,(h.top le_rfl).2] at h₄
  rw [he,coeff_add,coeff_X_mul,coeffX_coeff,(h.top le_rfl).1] at h₂
  norm_num [symbol,coeff_ofNat_mul,coeff_X_pow_mul',coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₄ h₂
  linear_combination h₂+4*h₄

variable [CharZero K] [IsAlgClosed K]

theorem incompatible (h : Inside P F S Z z d 5)
    (hv : (24*border P*coeffX P 2-11*(coeffX P 1)^2).natDegree ≤ 77)
    (hl : (X*coeffX P 1+12*symbol a b c d*border P).natDegree ≤ 41)
    (h₁ : SeventeenLink.Contact (coeffX P 2) Z 1) (h₂ : SeventeenLink.Contact (coeffX P 2) Z (-1)) : False := by
  obtain ⟨Y,hy⟩ := contact_factor h.deep h₁ h₂
  obtain ⟨h₀,he,hq⟩ := h.reduced_low hy
  have hd := h.reduced_degree_le (k := 3) hy hv
  have hc : (reduced Z Y).coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨e₁,e₂,e₃,e₄⟩ := evaluate_four (by omega : (reduced Z Y).natDegree ≤ 4) he
  obtain ⟨a₁,a₂,a₃,a₄⟩ := evaluate_five h.degree h.zero
  obtain ⟨hpos,kpos⟩ := h₁.reduced_values (by simp) hy
  obtain ⟨hneg,kneg⟩ := h₂.reduced_values (by simp) hy
  rw [e₁,hc,a₁] at hpos
  rw [e₂,hc,a₂] at hneg
  rw [e₃,hc,a₁,a₃] at kpos
  rw [e₄,hc,a₂,a₄] at kneg
  obtain ⟨_,_,_,_,site⟩ := h.site
  refine scalar_test (tests site.term site.jet.jet) h.sixth h.seventh h.anchor h.correct
    h.base h.move (relation h hl) h₀ hq rfl rfl ?_
  apply interpolation (b := Z.coeff 3+Z.coeff 5) (e := 3*Z.coeff 3+5*Z.coeff 5)
    (r := (reduced Z Y).coeff 3)
  · linear_combination hpos
  · linear_combination hneg
  · linear_combination kpos
  · linear_combination -kneg

end J2.SeventeenPair
