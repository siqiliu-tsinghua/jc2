module

public import J2.RatioMoment.Control
public import J2.Residue.Dilate

/-! # Affine changes of the marked points in a polynomial moment test -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder

variable {K : Type*} [Field K] {P Q : Plane K} {f : K[X]} {z b a : K}
    {n p m d E L i N : ℕ}

private theorem pullback (f : K[X]) (z : K) (hb : b ≠ 0) :
    subst (MvPolynomial.C (1:K)*x K) (MvPolynomial.C b*y K)
      (center z (vertical (f.comp (C b⁻¹*(X-C z))))) = vertical f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,map_add,map_add,map_add,map_add,hp,hq]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp]
    simp only [map_mul,map_pow,map_sub,vertical_C,vertical_X,center,subst_C,subst_y,
      add_sub_cancel_right]
    rw [← mul_assoc (MvPolynomial.C b⁻¹),← map_mul,inv_mul_cancel₀ hb,map_one,one_mul]

/-- Shift and rescale both coordinates after choosing the polynomial weight.
The inverse affine image has no larger degree. -/
theorem affine (hm : 0 < m)
    (hw : ∀ g : K[X], g.natDegree ≤ d → AtIndex (P^n) (vertical g*Q^p) m N i 0)
    (hf : f.natDegree ≤ d) (z : K) (hb : b ≠ 0) (ha : a ≠ 0) (β : K) :
    AtIndex ((dilate 1 b a (center z P))^n) (vertical f*(dilate 1 b β (center z Q))^p)
      m N i 0 := by
  have hd : (f.comp (C b⁻¹*(X-C z))).natDegree ≤ d := by
    rw [natDegree_comp,natDegree_C_mul (inv_ne_zero hb),natDegree_X_sub_C,mul_one]
    exact hf
  obtain ⟨B,R,hw,he⟩ := hw _ hd
  have hg := (hw.shift z).scale 1 hb (pow_ne_zero n ha) (β^p)
  have h₁ : dilate 1 b (a^n) (center z (P^n)) = (dilate 1 b a (center z P))^n := by
    rw [dilate,dilate,mul_pow,map_pow,map_pow,map_pow]
  have h₂ : dilate 1 b (β^p) (center z (vertical (f.comp (C b⁻¹*(X-C z)))*Q^p)) =
      vertical f*(dilate 1 b β (center z Q))^p := by
    rw [dilate,dilate,map_mul,map_mul,pullback _ _ hb,map_pow,map_pow,map_pow,mul_pow]
    ring
  rw [h₁,h₂] at hg
  refine ⟨_,_,hg,?_⟩
  rw [entry_dilate,shift_entry hw.low hm,he,mul_zero]

theorem Control.affine (h : Control (P^n) (Q^p) m E L) (hi : i < N)
    (hq : ∀ j < i, Quiet (P^n) (Q^p) N j) (hf : f.natDegree ≤ d)
    (hh : L*m+(d+1)*E < i*m+E*m) (z : K) (hb : b ≠ 0) (ha : a ≠ 0) (β : K) :
    AtIndex ((dilate 1 b a (center z P))^n) (vertical f*(dilate 1 b β (center z Q))^p)
      m N i 0 := by
  exact RatioMoment.affine h.pos (fun _ hg => h.test hi hq hg hh) hf z hb ha β

end J2.RatioMoment
