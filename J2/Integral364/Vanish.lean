module

public import J2.Integral364.High

/-! # Incompatibility of the three upper coefficients -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharP K 19] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

namespace Energy

theorem empty (hd : d ≠ 0)
    (hu : z10 a d 1 = 0) (hv : z9 a d 1 = 0) (hw : z8 a d 1 = 0) : False := by
  unfold z10 at hu
  unfold z9 at hv
  unfold z8 at hw
  have ha : a ≠ 0 := by
    rintro rfl
    apply hd
    apply mul_left_cancel₀ (unit19 (K := K) 3 (by decide))
    linear_combination -hu
  have hm : a^4+6*a^3+12*a^2+14*a+3 = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination (a+3)^2*hv-(4*a^3+22*a^2+29*a+d*(-a-3)+3)*hu
  have hn : a^4+6*a^3+10*a^2+10*a+1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (unit19 (K := K) 3 (by decide)) (pow_ne_zero 2 ha))
    linear_combination (a+3)^2*hw-(6*a^4+27*a^3+9*a^2-24*a+d*(3*a^2+33*a+72))*hu
  have he : a+1 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by
    apply mul_left_cancel₀ (unit19 (K := K) 2 (by decide))
    linear_combination hm-hn)
  apply hd
  apply mul_left_cancel₀ (unit19 (K := K) 2 (by decide))
  linear_combination -hu-(a+d)*he

theorem vanish (hd : d ≠ 0) (ht : t ≠ 0) (h : (C (629856*d^6*t^2)*
    (C (z10 a d t)*X^10+C (z9 a d t)*X^9+C (z8 a d t)*X^8+lowPart a d t)).natDegree ≤ 7) :
    False := by
  have hh (i) (hi : 7 < i) := coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)
  have hn : 629856*d^6*t^2 ≠ 0 := mul_ne_zero
    (mul_ne_zero (unit19 629856 (by decide)) (pow_ne_zero _ hd)) (pow_ne_zero _ ht)
  have hl (i) (hi : 7 < i) := coeff_eq_zero_of_natDegree_lt ((low_degree a d t).trans_lt hi)
  have hu := hh 10 (by decide)
  have hv := hh 9 (by decide)
  have hw := hh 8 (by decide)
  rw [coeff_C_mul] at hu hv hw
  replace hu := (mul_eq_zero.mp hu).resolve_left hn
  replace hv := (mul_eq_zero.mp hv).resolve_left hn
  replace hw := (mul_eq_zero.mp hw).resolve_left hn
  norm_num [coeff_add,coeff_C_mul_X_pow,hl 8 (by decide),hl 9 (by decide),
    hl 10 (by decide)] at hu hv hw
  apply empty (a := a/t) (d := d/t^2) (div_ne_zero hd (pow_ne_zero _ ht))
  · unfold z10 at hu ⊢
    field_simp
    linear_combination hu
  · unfold z9 at hv ⊢
    field_simp
    linear_combination hv
  unfold z8 at hw ⊢
  field_simp
  linear_combination hw

end Energy

end J2.Integral364
