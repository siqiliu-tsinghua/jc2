module

public import J2.TwoTwentyFour.Seventh.Model

/-! # Constant spectral coefficients down to the constant term -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Seventh
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {Q : Plane K} {J : K} {h b u v : Polynomial K}

theorem integrate (x y : Polynomial K) (he : derivative x = derivative y) :
    ∃ z : K, x = y+C z := by
  have ht := derivative_eq_zero.mp (show derivative (x-y) = 0 by rw [map_sub,he,sub_self])
  exact ⟨_,by rw [← eq_C_of_natDegree_eq_zero ht]; ring⟩

structure Positive (Q : Plane K) (h b u v : Polynomial K) (a c d l e m n w : K) : Prop where
  q1 : slice Q 7 = C a
  q2 : slice Q 6 = 16*h+C c
  q3 : slice Q 5 = 14*C a*h + C d
  q4 : slice Q 4 = 8*b+12*C c*h+96*h^2+C l
  q5 : slice Q 3 = 7*b*C a+8*u+70*C a*h^2+10*C d*h+C e
  q6 : slice Q 2 = 6*b*C c+64*b*h+7*u*C a+8*v+48*C c*h^2+256*h^3+8*h*C l+C m
  q7 : slice Q 1 = 42*b*C a*h + 5*b*C d + 6*u*C c + 32*u*h + 7*v*C a + 140*C a*h^3 + 30*C d*h^2 + 6*C e*h + C n
  q8 : slice Q 0 = 8*b^2+24*b*C c*h+128*b*h^2+4*b*C l+14*u*C a*h+5*u*C d+6*v*C c+32*v*h+64*C c*h^3+256*h^4+16*h^2*C l+4*h*C m+C w

set_option maxHeartbeats 4000000 in
theorem positive (g : Model Q h b u v J) : ∃ a c d l e m n w, Positive Q h b u v a c d l e m n w := by
  obtain ⟨a,q1⟩ : ∃ a : K, slice Q 7 = C a := by
    suffices ∃ a : K, slice Q 7 = 0+C a from by simpa using this
    apply integrate
    have he := g.zero 12 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    exact he
  obtain ⟨c,q2⟩ : ∃ c : K, slice Q 6 = 16*h+C c := by
    apply integrate
    have he := g.zero 11 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q1] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨d,q3⟩ : ∃ d : K, slice Q 5 = 14*C a*h+C d := by
    apply integrate
    have he := g.zero 10 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q1,q2] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨l,q4⟩ : ∃ l : K, slice Q 4 = 8*b+12*C c*h+96*h^2+C l := by
    apply integrate
    have he := g.zero 9 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q1,q2,q3] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨e,q5⟩ : ∃ e : K, slice Q 3 = 7*b*C a+8*u+70*C a*h^2+10*C d*h+C e := by
    apply integrate
    have he := g.zero 8 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q1,q2,q3,q4] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨m,q6⟩ : ∃ m : K, slice Q 2 = 6*b*C c+64*b*h+7*u*C a+8*v+48*C c*h^2+256*h^3+8*h*C l+C m := by
    apply integrate
    have he := g.zero 7 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q1,q2,q3,q4,q5] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨n,q7⟩ : ∃ n : K, slice Q 1 = 42*b*C a*h + 5*b*C d + 6*u*C c + 32*u*h + 7*v*C a + 140*C a*h^3 + 30*C d*h^2 + 6*C e*h+C n := by
    apply integrate
    have he := g.zero 6 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q1,q2,q3,q4,q5,q6] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨w,q8⟩ : ∃ w : K, slice Q 0 = 8*b^2+24*b*C c*h+128*b*h^2+4*b*C l+14*u*C a*h+5*u*C d+6*v*C c+32*v*h+64*C c*h^3+256*h^4+16*h^2*C l+4*h*C m+C w := by
    apply integrate
    have he := g.zero 5 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q1,q2,q3,q4,q5,q6,q7] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0)
    linear_combination -he
  exact ⟨a,c,d,l,e,m,n,w,q1,q2,q3,q4,q5,q6,q7,q8⟩

end J2.TwoTwentyFour.Seventh
