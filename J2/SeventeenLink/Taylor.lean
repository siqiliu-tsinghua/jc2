module

public import J2.SeventeenLink.Light
public import J2.SeventeenLink.Numerator
public import J2.Cusp.Center

/-! # Taylor coefficients of the two horizontal rows along an ordinary tangent -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}
variable {Z Y : K[X]}


def jetAt (r : K) (f : K[X]) (i : ℕ) := (f.comp (X+C r)).coeff i

theorem jet_formula (hr : r^2 = 1) (n k : ℕ) (f : K[X]) :
    let g := X^n*((X^2-1)^k*f)
    (∀ i < k, jetAt r g i = 0) ∧
    jetAt r g k = r^n*(2*r)^k*f.eval r ∧
    jetAt r g (1+k) = ((n:K)*r^(n-1)*(2*r)^k+r^n*k*(2*r)^(k-1))*f.eval r+
      r^n*(2*r)^k*(derivative f).eval r := by
  intro g
  let u := X+C r
  have hu : u^2-1 = X*(X+C (2*r)) := by
    have he := congrArg (C : K →+* K[X]) hr
    rw [map_pow,map_one] at he
    unfold u
    rw [map_mul,map_ofNat]
    linear_combination he
  let h := u^n*(X+C (2*r))^k*f.comp u
  have hh : g.comp u = X^k*h := by
    unfold g h
    rw [mul_comp,mul_comp,pow_comp,pow_comp,sub_comp,pow_comp,X_comp,one_comp,hu,mul_pow]
    ring
  change (∀ i < k, (g.comp u).coeff i = 0) ∧ _ ∧ _
  unfold jetAt
  change _ ∧ (g.comp u).coeff k = _ ∧ (g.comp u).coeff (1+k) = _
  rw [hh]
  refine ⟨X_pow_dvd_iff.mp (dvd_mul_right _ _),?_,?_⟩
  · conv_lhs => arg 2; rw [← zero_add k]
    rw [coeff_X_pow_mul,coeff_zero_eq_eval_zero]
    simp [h,u,eval_comp]
  · rw [coeff_X_pow_mul]
    have he : h.coeff 1 = (derivative h).eval 0 := by
      rw [← coeff_zero_eq_eval_zero,coeff_derivative]; simp
    rw [he]
    simp [h,u,derivative_mul,derivative_pow,derivative_comp,eval_comp]
    left
    ring

private theorem vanishing (h : zoom 2 1 P = x K^8*B) (hb : (border B).rootMultiplicity 0 = 4)
    (hi : i+2*j ≤ 8) (hj : j < 4) : (coeffX P i).coeff j = 0 := by
  rw [coeffX_coeff,← entry_zoom 2 (by decide : 0 < 1),h,one_mul]
  rcases hi.eq_or_lt with he|hl
  · rw [he,show 8 = 0+8 by rfl,entry_pad,entry,← border_coeff]
    rw [row_order_zero] at hb
    exact coeff_eq_zero_of_lt_natTrailingDegree (hb.symm ▸ hj)
  exact entry_x_pow_mul hl _ _

theorem shifted (h : zoom 2 1 (translateY (C z*X) (center r P)) = x K^8*B)
    (hb : (border B).rootMultiplicity 0 = 4) :
    jetAt r (coeffX P 1) 3+4*z*jetAt r (border P) 4 = 0 ∧
    ∀ i < 4, 2*jetAt r (coeffX P 2) i+2*z*((i:K)+1)*jetAt r (coeffX P 1) (i+1)+
      z^2*((i:K)+1)*(i+2:K)*jetAt r (border P) (i+2) = 0 := by
  have h₀ : (C z*X).eval 0 = 0 := by simp
  have h₁ := vanishing h hb (by decide : 1+2*3 ≤ 8) (by decide)
  rw [translateY_first h₀,coeffX_center,border_center] at h₁
  norm_num [coeff_C_mul,coeff_derivative] at h₁
  constructor
  · unfold jetAt
    linear_combination h₁
  intro i hi
  have h₂ := congrArg (fun f : K[X] => f.coeff i) (translateY_second h₀ (center r P))
  rw [coeff_ofNat_mul,vanishing h hb (by omega) hi,mul_zero,coeffX_center,
    coeffX_center,border_center] at h₂
  norm_num [mul_assoc,← map_pow,coeff_C_mul,coeff_ofNat_mul,coeff_derivative] at h₂
  unfold jetAt
  linear_combination -h₂

end J2.SeventeenLink
