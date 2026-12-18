module

public import J2.Residue.Regular
public import J2.Residue.Zoom

/-! # Matching the original axis up to order five -/

@[expose] public section
noncomputable section
namespace J2.Eleven375
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K] {A : K[X]} {z a b c d e : K}

def fit {R : Type*} [CommRing R] (s L a b c d e : R) :=
  L^4-(a*L^5+b*(s*L^4)+c*(s^2*L^3)+d*(s^3*L^2)+e*(s^4*L))

private theorem next (ha : A.eval 0 ≠ 0) (R : K[X]) (j : ℕ) :
    ∃ b : K, ∃ Q : K[X], R - C b*A^j = X*Q := by
  refine ⟨R.eval 0/(A.eval 0)^j,X_dvd_iff.mpr ?_⟩
  rw [coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,eval_pow,
    div_mul_cancel₀ _ (pow_ne_zero _ ha),sub_self]

theorem choose (ha : A.eval 0 ≠ 0) :
    ∃ a b c d e : K, X^5 ∣ fit X A (C a) (C b) (C c) (C d) (C e) := by
  obtain ⟨a,R,h₀⟩ := next ha (A^4) 5
  obtain ⟨b,S,h₁⟩ := next ha R 4
  obtain ⟨c,T,h₂⟩ := next ha S 3
  obtain ⟨d,U,h₃⟩ := next ha T 2
  obtain ⟨e,V,h₄⟩ := next ha U 1
  refine ⟨a,b,c,d,e,V,?_⟩
  unfold fit
  linear_combination h₀ + X*h₁ + X^2*h₂ + X^3*h₃ + X^4*h₄

theorem change_fit {R : Type*} [CommRing R] (s L Y a b c d e : R) (h : s^5 ∣ L-Y)
    (hd : s^5 ∣ fit s Y a b c d e) : s^5 ∣ fit s L a b c d e := by
  let I := Ideal.span ({s^5} : Set R)
  let φ := Ideal.Quotient.mk I
  have he : φ L = φ Y := sub_eq_zero.mp
    ((map_sub φ L Y).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr h)))
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  have hh : φ (fit s Y a b c d e) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  change φ _ = 0
  simpa only [fit,map_sub,map_add,map_mul,map_pow,he] using hh

theorem zoom_fit {p : K[X]} (hp : p.eval 0 = 0) (hz : z ≠ 0) (u : K) :
    ∃ a b c d e : K, x K^5 ∣ zoom 5 1 (subst (x K) (y K+along p)
      (fit (x K) (y K-MvPolynomial.C z-MvPolynomial.C u*x K)
        (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) (MvPolynomial.C d)
        (MvPolynomial.C e))) := by
  let A := p-C z-C u*X
  have ha : A.eval 0 ≠ 0 := by simp [A,hp,hz]
  obtain ⟨a,b,c,d,e,h⟩ := choose ha
  refine ⟨a,b,c,d,e,?_⟩
  simp only [zoom,pow_one,subst_x,subst_y,map_add,subst_along,
    fit,map_pow,map_sub,map_mul,subst_C]
  refine change_fit (Y := along A) _ _ _ _ _ _ _ ?_ ?_
  · refine ⟨y K,?_⟩
    simp only [A,map_sub,map_mul,along_C,along_X]
    ring
  simpa only [fit,map_sub,map_pow,map_add,map_mul,along_X,along_C] using map_dvd along h

end J2.Eleven375
