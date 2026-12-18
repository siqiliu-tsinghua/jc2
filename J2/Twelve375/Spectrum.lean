module

public import J2.Twelve375.Columns

/-! # Explicit residue after removing the first column -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}
variable {t : Jet K} {d r : K}

theorem end_line :
    ((1-X)^10 : K[X]).coeff 8 = 45 ∧
    ((1-X)^10 : K[X]).coeff 9 = -10 ∧
    ((1-X)^10 : K[X]).coeff 10 = 1 := by
  rw [show ((1-X)^10 : K[X]) = 1 - C 10*X + C 45*X^2 - C 120*X^3 + C 210*X^4 -
      C 252*X^5 + C 210*X^6 - C 120*X^7 + C 45*X^8 - C 10*X^9 + X^10 by
      norm_num [map_ofNat]; ring]
  norm_num [coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_one]

theorem quotient_border (hp : border P = X^6) (hq : border Q = X^10)
    (hu : border U = (1-X)^10) (hl : Bound (axis 1) (U*Q-P^3*R) 17) :
    (border R).coeff 0 = 45 ∧ (border R).coeff 1 = -10 ∧ (border R).coeff 2 = 1 := by
  have hv (i : ℕ) : (border R).coeff i = ((1-X)^10 : K[X]).coeff (i+8) := by
    have he : (border (U*Q-P^3*R)).coeff (i+18) = 0 := by
      rw [border_coeff,← entry,← slice_coeff,hl.slice_zero (by omega),coeff_zero]
    rw [map_sub,map_mul,map_mul,map_pow,hp,hq,hu,← pow_mul,coeff_sub,
      show i+18=i+8+10 by omega,coeff_mul_X_pow,
      show i+8+10=i+6*3 by omega,coeff_X_pow_mul,sub_eq_zero] at he
    exact he.symm
  rw [hv,hv,hv]
  exact end_line

theorem second_product (hp : border P = X^6) (hp₁ : coeffX P 1 = 0)
    (hq : border Q = X^10) (hq₁ : coeffX Q 1 = 0) (U R : Plane K) :
    coeffX (U*Q-P^3*R) 2 = X^10*coeffX U 2 + coeffX Q 2*border U -
      (X^18*coeffX R 2 + 3*X^12*coeffX P 2*border R) := by
  rw [coeffX_sub,show P^3 = P*P*P by ring]
  norm_num [coeffX_mul,Finset.sum_range_succ,hp,hp₁,hq,hq₁]
  ring

theorem source_read (A B D E : K[X]) (a b c u v w : K) :
    (X^10*A+(C u*X^7+C v*X^8+C w*X^9)*B-
      (X^18*D+3*X^12*(C a*X^3+C b*X^4+C c*X^5)*E)).coeff 17 =
      A.coeff 7 + u*B.coeff 10 + v*B.coeff 9 + w*B.coeff 8 -
        3*(a*E.coeff 2 + b*E.coeff 1 + c*E.coeff 0) := by
  rw [show 3*X^12*(C a*X^3+C b*X^4+C c*X^5)*E =
    C 3*(C a*(X^15*E)+C b*(X^16*E)+C c*(X^17*E)) by norm_num [map_ofNat]; ring,
    add_mul,add_mul,mul_assoc (C u),mul_assoc (C v),mul_assoc (C w)]
  norm_num [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow_mul']
  ring

theorem Tidy.spectrum [CharZero K] (h : Tidy P Q t d J)
    (h25 : entry P 2 5 = -r-3*t.a)
    (h24 : entry P 2 4 = -25/11) (h28 : entry Q 2 8 = -125/33) :
    108*t.a = -60*r+348/11+360*d^2 := by
  obtain ⟨hm,hp⟩ := h.left.fixed
  have hq := h.right.fixed.2
  have hp₁ := h.left.first_zero h.first
  have hq₁ := h.right.first_zero h.other_first
  obtain ⟨R,hl,he⟩ := exact_moment hm h.nz h.eqn
  obtain ⟨hr₀,hr₁,hr₂⟩ := quotient_border hp hq (source_border t d) hl
  rw [← coeffX_coeff,second_product hp hp₁ hq hq₁,h.left.second_shape (by decide),
    h.right.second_shape (by decide)] at he
  norm_num only at he
  obtain ⟨hb₈,hb₉,hb₁₀⟩ := end_line (K := K)
  rw [source_read,coeffX_coeff,source_column,source_border,hr₀,hr₁,hr₂,hb₈,hb₉,hb₁₀,
    h24,h28,h.main,h.outer.1,h25] at he
  have hi := h.inner1
  rw [h25] at hi
  linear_combination he - 15*hi

end J2.Twelve375
