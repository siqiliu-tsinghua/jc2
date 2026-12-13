module

public import J2.Conjugate.Correct
public import J2.Transfer.Quadratic

/-! # Clearing the denominators of the conjugate chart

Write t = X/D², v = D/Y and w = 1 - c t v² with D = Y² - cX.
In these variables D = v²/w, Y = v/w and X = t v⁴/w².
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Conjugate
open Eleven Residue TwoRoots QuadraticChart

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {n m l k i j : ℕ}
  {d e : Exponent} {J c z : K} {f : Polynomial K}

def den (c : K) := 1-C c*x K*y K^2

def numerator (c : K) (H : Plane K) :=
  ∑ d ∈ H.support, C (H.coeff d)*(y K^(2*d 0+d 1)*den c^(18-(d 0+d 1)))

def block (c a : K) (d : Exponent) :=
  C a * (x K^d 0 * y K^(height 3 d)) * den c^(36-(2*d 0+d 1))

def series (c : K) (P : Plane K) :=
  ∑ d ∈ P.support, block c (P.coeff d) d

theorem den_bound (c : K) : Bound (axis 1) (den c) 2 :=
  Bound.sub (by simpa using (bound_C (axis 1) (1:K)).mono (by decide : (0:ℤ) ≤ 2))
    (((bound_x K _).C_mul _).mul ((bound_y K _).pow _))

theorem den_ne (c : K) : den c ≠ 0 := by
  intro he
  have hh := congrArg border he
  simp [den] at hh

theorem numerator_bound (c : K) (h : Bound ordinary P 18) :
    Bound (axis 1) (numerator c P) 36 := by
  apply bound_sum
  intro d hd
  have hh := h _ hd
  rw [wt_ordinary,degree_pair] at hh
  exact ((((bound_y K (axis 1)).pow _).mul ((den_bound c).pow _)).C_mul _).mono
    (by simp only [axis,ite_true]; omega)

section
variable (c : K)
local notation "ι" => embed K

theorem eval_numerator (h : Bound ordinary P 18) :
    ι (numerator c P) = (ι (den c))^18 *
      atPair (TwoRoots.base K) (ι (y K)^2/ι (den c)) (ι (y K)/ι (den c)) P := by
  conv_rhs => rw [P.as_sum]
  rw [numerator,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hl := h _ hd
  rw [wt_ordinary,degree_pair] at hl
  have hn := (map_ne_zero_iff (embed K) (inj K)).mpr (den_ne c)
  have he : ι (den c)^18 = ι (den c)^(18-(d 0+d 1))*ι (den c)^(d 0+d 1) := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,map_mul,map_mul,map_pow,map_pow,
    at_C,at_x,at_y,div_pow,div_pow,← pow_mul,he,pow_add,pow_add]
  change ι (C _) * _ = _ * (ι (C _) * _)
  field_simp

theorem eval_series (h : Bound (dir 2 1) P 36) (hl : Bound (inward 1 4) P (-33)) :
    ι (y K)^33 * ι (series c P) = ι (den c)^36 *
      atPair (TwoRoots.base K) (ι (x K)*ι (y K)^4/ι (den c)^2) (ι (y K)/ι (den c)) P := by
  conv_rhs => rw [P.as_sum]
  rw [series,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hu := h _ hd
  have hv := hl _ hd
  rw [wt_dir] at hu
  rw [wt_inward] at hv
  have hn := (map_ne_zero_iff (embed K) (inj K)).mpr (den_ne c)
  have he : ι (den c)^36 =
      ι (den c)^(36-(2*d 0+d 1))*ι (den c)^(2*d 0+d 1) := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have hw : ι (y K)^33*ι (y K)^height 3 d = (ι (y K)^4)^d 0*ι (y K)^d 1 := by
    rw [← pow_mul,← pow_add,← pow_add,height,show 33+(4*d 0+d 1-11*3) = 4*d 0+d 1 by omega]
  rw [block,monomial_pair,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,
    map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,div_pow,div_pow,mul_pow,he,pow_add,pow_mul]
  change _ = _ * (ι (C (P.coeff d)) * _)
  field_simp
  linear_combination ι (C (P.coeff d)) * hw

theorem chart_eq {H : Plane K} (hH : Bound ordinary H 18)
    (h : Bound (dir 2 1) P 36) (hl : Bound (inward 1 4) P (-33))
    (he : P = subst (delta c) (y K) H) :
    den c^18*numerator c H = y K^33 * series c P := by
  apply inj K
  rw [map_mul,map_pow,eval_numerator c hH,map_mul,map_pow,eval_series c h hl,he,at_subst,
    at_y,delta,map_sub,map_mul,map_pow,at_y,at_x,at_C]
  have ht : (ι (y K)/ι (den c))^2 - TwoRoots.base K c *
      (ι (x K)*ι (y K)^4/ι (den c)^2) = ι (y K)^2/ι (den c) := by
    have hn := (map_ne_zero_iff (embed K) (inj K)).mpr (den_ne c)
    change _ - ι (C c) * _ = _
    field_simp
    simp only [den,map_sub,map_one,map_mul,map_pow]
    ring
  rw [ht,← mul_assoc,← pow_add]

end
end J2.Conjugate
