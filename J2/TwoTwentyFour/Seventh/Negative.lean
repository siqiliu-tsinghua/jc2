module

public import J2.TwoTwentyFour.Seventh.Positive

/-! # The first three negative spectral coefficients of the sextic -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Seventh
open Polynomial

variable {K : Type*} [Field K] {Q : Plane K} {J a c d l e m n w : K}
  {h b u v : Polynomial K}

def first (h b u v : Polynomial K) (a d l e n : K) :=
    C a*(140*h^4 + (7*b^2 + 84*b*h^2 + 28*v*h)) +
      (C d*(40*h^3 + (20*b*h + 10*v)) +
        (C e*(12*h^2 + 6*b) + 4*(2*(4*b+C l)*u+C n*h)))

def last (h R u T : Polynomial K) (n : K) :=
  8*u*T-32*R*u*h+8*C n*h^2+C n*R

set_option maxHeartbeats 1600000 in
theorem first_identity (f : Positive Q h b u v a c d l e m n w) :
    slice (jac (form h b u v) Q) 4 = 3*derivative (first h b u v a d l e n) := by
  rw [bracket]
  norm_num [Finset.sum_range_succ,p,f.q1,f.q2,f.q3,f.q4,f.q5,f.q6,f.q7,f.q8,
    first,derivative_mul,derivative_pow,map_ofNat]
  ring

set_option maxHeartbeats 1000000 in
theorem second_identity (f : Positive Q h b u v 0 c 0 l 0 m n w) :
    slice (jac (form h b u v) Q) 3 =
      3*derivative ((4*b+C l)*(8*v+C m)+16*u^2) := by
  rw [bracket]
  norm_num [Finset.sum_range_succ,p,f.q1,f.q2,f.q3,f.q4,f.q5,f.q6,f.q7,f.q8,
    derivative_mul,derivative_pow,map_ofNat]
  ring

set_option maxHeartbeats 1000000 in
theorem last_identity (f : Positive Q h b u v 0 c 0 l 0 m n w) :
    2*slice (jac (form h b u v) Q) 2 =
      3*derivative (last h (4*b+C l) u (8*v+C m) n) +
        144*h*derivative (2*(4*b+C l)*u+C n*h) := by
  rw [bracket]
  norm_num [Finset.sum_range_succ,p,f.q1,f.q2,f.q3,f.q4,f.q5,f.q6,f.q7,f.q8,
    last,derivative_mul,derivative_pow,map_ofNat]
  ring

variable [CharZero K]

theorem fixed (g : Model Q h b u v J) (f : Positive Q h b u v a c d l e m n w) :
    (first h b u v a d l e n).natDegree = 0 := by
  rw [← derivative_eq_zero]
  apply mul_left_cancel₀ (by norm_num : (3:Polynomial K) ≠ 0)
  rw [← first_identity f,g.source.1.slice_zero (by decide),mul_zero]

theorem three (g : Model Q h b u v J) (hj : J ≠ 0) (f : Positive Q h b u v 0 c 0 l 0 m n w) :
    ∃ α β δ κ : K, κ ≠ 0 ∧
      2*(4*b+C l)*u+C n*h = C α ∧
      (4*b+C l)*(8*v+C m)+16*u^2 = C β ∧
      last h (4*b+C l) u (8*v+C m) n = C κ*X^8 + C δ := by
  have hh : derivative (2*(4*b+C l)*u+C n*h) = 0 := by
    have ht := fixed g f
    simp only [first,map_zero,zero_mul,zero_add] at ht
    rw [← derivative_eq_zero,derivative_mul,derivative_ofNat,zero_mul,zero_add] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  have ht : derivative ((4*b+C l)*(8*v+C m)+16*u^2) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (3:Polynomial K) ≠ 0)
    rw [← second_identity f,g.source.1.slice_zero (by decide),mul_zero]
  have he := last_identity f
  rw [hh,mul_zero,add_zero,g.source.2] at he
  let κ := J/12
  have hk : 12*C κ = C J := by
    rw [← map_ofNat C 12,← map_mul,mul_div_cancel₀ _ (by norm_num)]
  have hd : derivative (last h (4*b+C l) u (8*v+C m) n) = derivative (C κ*X^8) := by
    apply mul_left_cancel₀ (by norm_num : (3:Polynomial K) ≠ 0)
    rw [← he,derivative_mul,derivative_C,zero_mul,zero_add,derivative_X_pow]
    norm_num [map_ofNat]
    linear_combination -2*X^7*hk
  obtain ⟨δ,hδ⟩ := integrate _ _ hd
  exact ⟨_,_,δ,κ,div_ne_zero hj (by norm_num),eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hh),
    eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp ht),hδ⟩

end J2.TwoTwentyFour.Seventh
