module

public import J2.TwentyFour396.ScaledRows
public import J2.TwentyFour396.Quadratic
public import J2.TwentyFour396.Layers
import J2.TwoRoots.Bracket
import J2.Quintic.Shift

/-! # Reading the first three equations from the scaled Jacobian -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {k h b D : K}

private theorem side_row (P : Plane K) (i : ℕ) (m : ℤ) :
    coeffX (side m P) i = (m:K[X])*coeffX P i - GD.radial (coeffX P i) := by
  have h : (m:Plane K) = vertical (m:K[X]) := by rw [map_intCast]
  rw [side,coeffX_sub,h,← vertical_X,coeffX_vertical_mul,coeffX_vertical_mul,coeffX_dy]
  rfl

private theorem bracket_row (P Q : Plane K) (n : ℕ) :
    coeffX (bracket P Q) n = ∑ i ∈ Finset.range (n+1),
      entry i (n-i) (coeffX P i) (coeffX Q (n-i)) := by
  rw [bracket,coeffX_sub,coeffX_mul,coeffX_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [side_row,side_row,coeffX_radial,coeffX_radial]
  norm_num [entry]
  ring

private theorem load_row (k h D : K) (n : ℕ) :
    coeffX (loadTerm k h D) n =
      (if n = 0 then C (2*k)*X^16 else 0)+(if n = 1 then C (2*k)*X^16 else 0)-
      (if n = 3 then C (2*k*h)*X^17 else 0)-(if n = 6 then C (2*k*D)*X^18 else 0) := by
  have he : loadTerm k h D =
      x K^0*vertical (C (2*k)*X^16)+x K^1*vertical (C (2*k)*X^16)-
      x K^3*vertical (C (2*k*h)*X^17)-x K^6*vertical (C (2*k*D)*X^18) := by
    simp [loadTerm]
    ring
  rw [he,coeffX_sub,coeffX_sub,coeffX_add]
  simp only [coeffX_x_vertical]

theorem product_coeff (p q : K[X]) (n : ℕ) :
    (p*q).coeff n = ∑ j ∈ Finset.range (n+1), p.coeff j * q.coeff (n-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => p.coeff j*q.coeff k)]

theorem read_layers [CharZero K]
    (hp : Bound heavy P (-21)) (hq : Bound heavy Q (-28))
    (ht : border P = X^21*joint b^3) (hu : border Q = X^28*joint b^4)
    (hk : k ≠ 0) (he : localJac 9 12 P Q =
      MvPolynomial.C (-(2*k))*x K^16*(y K+1-MvPolynomial.C h*x K-MvPolynomial.C D*x K^2)) :
    Layers (coeffX (scaled 3 P)) (coeffX (scaled 4 Q)) b h k := by
  have hh (n : ℕ) := congrArg (fun U => coeffX U n) (scaled_source hp hq he)
  simp only [bracket_row,load_row] at hh
  have h₀ := hh 0
  have h₁ := hh 1
  have h₂ := hh 2
  have h₃ := hh 3
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,
    ↓reduceIte,zero_add,add_zero,sub_zero,zero_sub] at h₀ h₁ h₂ h₃
  rw [map_mul,map_ofNat] at h₀
  have htop := scaled_border (r := 3) hp ht
  have hbot := scaled_border (r := 4) hq hu
  refine ⟨Corner.of_entry ?_ ?_ (scaled_degree (r := 3) hp 0) (scaled_degree (r := 4) hq 0) hk h₀,
    ?_,?_,?_,fun n _ => scaled_degree (r := 3) hp n,fun n _ => scaled_degree (r := 4) hq n,?_,?_,?_⟩
  · rw [htop]; simp [joint,coeff_zero_eq_eval_zero]
  · rw [hbot]; simp [joint,coeff_zero_eq_eval_zero]
  · rw [htop]; norm_num [joint,pow_succ,product_coeff,Finset.sum_range_succ,coeff_X,coeff_one,coeff_C]; ring
  · rw [htop]; norm_num [joint,pow_succ,product_coeff,Finset.sum_range_succ,coeff_X,coeff_one,coeff_C]; ring
  · rw [htop]; norm_num [joint,pow_succ,product_coeff,Finset.sum_range_succ,coeff_X,coeff_one,coeff_C]; ring
  · unfold linear; linear_combination h₁
  · unfold linear; linear_combination h₂
  · unfold linear
    rw [map_mul (C : K →+* K[X]) (2*k) h,map_mul,map_ofNat] at h₃
    linear_combination h₃

end J2.TwentyFour396
